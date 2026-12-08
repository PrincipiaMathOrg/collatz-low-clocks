import Collatz.Community.Ledger.TriplingClockNinePairReduction
import Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
namespace CollatzConjecture.TriplingClockNineZeroTripling
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
private def join (a b : String) : Route := .join (decode a) (decode b)
private def fund (a b : String) : Route := .interval (decode a) (decode b)
private structure Tile where
  seed : ℕ
  stride : ℕ
  factor : ℕ
  path : Route
private def tile : Fin 20 → Tile
  | 0 => ⟨472,1944,2,(join "DIDIDIDIDDGO" "OOHHIDIDIDIDIDIDIDIDGOHOHHOHHIDDDIDDIDROOHHHOHOHOHODDIDDDDI")⟩
  | 1 => ⟨544,729,5,(join "ODDIDDIDIIIDDDIIIDDGOOHOO" "ODDIDIIDDIIOOHHODDDDIDDD")⟩
  | 2 => ⟨691,729,5,(join "ODDIDDIDIIIDDDIIDDGOOHOH" "ODDIDDDDDDDII")⟩
  | 3 => ⟨791,2187,5,(join "DDDIDG" "ODDIDIIDDIIDIDIIDIIDGOHHIDIIGHOHOHOOHOOHHOOOHHIDI")⟩
  | 4 => ⟨1270,19683,5,(join "ODDIDDIDIIIDIDIDIDII" "ODDIDIIDDIIDIDIDIDIDR")⟩
  | 5 => ⟨1513,2187,5,(join "ODDIDDIDIIIDID" "ODDIDIIDDIIOOHHODDDDIDDDIIDIRHOHH")⟩
  | 6 => ⟨2249,6561,5,(join "DDDIDGOHODDIIIDDI" "ODDIDIIDDIIDIDIIDIIDGOHHIDIIGHOHOHOOHO")⟩
  | 7 => ⟨2971,6561,5,(join "ODDIDDIDIIIDIDDDIDGOHOOHHH" "ODDIDIIDDIIOOHHODDDDI")⟩
  | 8 => ⟨3056,59049,5,(join "ODDIDDIDIIIDIDGOHOHOOHODD" "ODDDDIIIDGO")⟩
  | 9 => ⟨3248,6561,5,(join "ODDIDGIDDIDIIDROOO" "ODDIDIIDDIIDIDIDDIIIDIIGHOHOOHHHHHHHHODDDGOOOOHHIDII")⟩
  | 10 => ⟨4186,6561,5,(join "ODDIDDIDIIIDIDI" "ODDIDIIDDIIDIDIDIDIDROOHOH")⟩
  | 11 => ⟨4598,6561,5,(join "ODDIDDIDIIDDII" "ODDIDIIDDIIOOHHIDDDIDIDDDIDIIDROOOOOHODDIIIIRHHHHOHGO")⟩
  | 12 => ⟨6373,6561,5,(join "ODDIDDIDIIID" "ODDIDIIDDIIDIDIDIDIDROOHOHOHO")⟩
  | 13 => ⟨10385,59049,5,(join "ODDIDDIDIIIDII" "ODDIDIIDDIIDDDIRH")⟩
  | 14 => ⟨22739,59049,5,(join "ODDIDDIDIIIDI" "ODDDDIIIDGOHHIDIIDIDIRH")⟩
  | 15 => ⟨29300,59049,5,(join "ODDIDDIDIIID" "ODDDDIIIDGOHHIDIIDIDIRHO")⟩
  | 16 => ⟨67523,177147,5,(join "ODDIDDIDIIIDIDGOHOHO" "ODDDDIIIDGOHHIDI")⟩
  | 17 => ⟨226130,531441,5,(join "ODDIDDIDIIIDIDGOHOHO" "ODDDDIIIDGOHHIDI")⟩
  | 18 => ⟨424162,531441,5,(join "DDDDDDDIDIDDI" "ODDIDIIDDIIDIDIDDDIDDIIDROOOOHOOOH")⟩
  | _ => ⟨0,1,6,(.split (.split (.split (fund "" "OOHH") (.split (fund "" "OOHOH") (.split (.split (join "DDDIDGOHOOHHHOHHHODDDDDDIDDDIIR" "ODDDDIIIDGOHHIDIIGHOHOOHHOHHOOOHHIDIIDDIDRDIDD") (.split (.split (.split (.split (join "ODDDDDDIDROOHHOOHODDIIIDGOHH" "OOHOOOOHODDIIIIDGOHHOHHHHODDDDIDIIDIDDIIDIDROOHO") (join "ODDIDGIDGOHHHOOOHHHOOH" "ODGOHOHOOOHHHODDIDDIDIDIRHOHOOHHOHODDIIDGOHHI")) (.split (.split (.split (join "ODDDDDDIDRO" "OOHOOOOHODDIIIIDGOHHOHHHOHHODDDDDDIIIIIRDIDIIDDI") (join "ODDDDDDIDROOHHOOHODDII" "OOHOOOOHOHGHODDIIDDIIDIIDIIDDIRHO")) (join "DDDIDGOHOOHHHOHHHHHODDIIDGOH" "ODGIDGOHHHOHOOHHHHHHIDDDDIDIDROOHOD")) (join "ODDDDDDIDR" "OOHOOOOHODDIIIIDGOHHOHHHOODDDDIDDDIIIDIRHOHHOOOOOHODDIIIIIRDIDIIDDII"))) (join "ODDDDDDIDROOHHOOHOHHHHIDD" "OOHOOOOHHIDIIDGOHHIDIIDIDIIDDIIGHOHHHHHH")) (.split (.split (join "DDDIDGOHOOHHHOHHHHODDDDDDII" "ODGOHOHOOOOHODDIIIIDDIDR") (.split (join "DDDDDDDIDHOHGOOOOOOHHHOHHHHII" "OOHOOOOOOHHIDIIIIDGOHHIDIIGHOH") (join "ODDDDDDIDROOHHOOH" "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOOOOOOOOHODDIIIIIIIRDI"))) (.split (join "ODDDDDDIDROOHHOOHOHGOOO" "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOOOOOOOHODDIII") (join "DDDDDDDIDHOHGOOOOOOHHHOHHH" "OOHOOOOOHHIDIIIDGOHHIDIIGHOHOOD"))))) (.split (.split (fund "" "OOHOOHOH") (join "OHODDDDDDIDRODDIDGOHOOOOHH" "OOHOOHOODDDDIDIDDDIIDIIDROOOOOOOHOHHOROOHODDIRHODDDDIDIIRHHOOHOOHODDIIDGIDD")) (join "ODDDDDDIDROOHH" "OOHOOHHIDDDDDIIDIDDGOOHHHOHHHHIIDIDIIDDIIGHOHHHHHHHHODDDDIDII"))))) (.split (.split (.split (fund "" "ODGOHHHOODDDDIDIDIRHOHOOHHHHI") (join "ODDIDGIDG" "OOODDDGOOOOHHIDIIIIIDDDI")) (fund "" "OOOHH")) (.split (.split (.split (.split (.split (join "DDDIDGOHOOHHHHHOODDDGOOO" "ODGOHHIDIIDIDDGOOHHHOHOOOOHODD") (.split (join "DDDIDGOHOOHHHHHOODDDGOOOH" "ODGOHHIDIIDIDDGOOHHHOHOOOOHOD") (join "ODDIDGIDGOHHHOOOOHH" "OODDDDIDRDIDDGOOHHHOHHOOHHHOHOHODDIDD"))) (fund "" "OOOOHOHH")) (.split (join "DDDIDGOHOOHHHHHO" "ODGIDGOHHHHHHOHHIDI") (.split (.split (join "DDDIDGOHOOHHHHHOODDDGOOOOO" "ODGOHHIDIIDIDDGOOHHHOHOOOOOOHODD") (.split (.split (join "ODDDDDDIDROOHHIDDG" "OOOOHOOOOHHIDDDDGOOOOHHIDIIIIIDIDIIDIIDII") (join "ODDIDGOHOOHOO" "OOODDDGOOOHOHHHHHHODDDDIDIDIRHOHODDI")) (join "ODDIDGIDGOHHHOOOOH" "OOODDDGOOOHOHHHHHODDIIIDD"))) (.split (.split (join "DDDIDGOHOOHHHHHOODDD" "ODGOHHIDIIDIDDGOOHHHOHOOOOOOOHODDIIIIIIR") (.split (.split (join "DDDIDGOHOO" "ODGOHHIDIIGHOHOOHOHOHHOHHIDIDRDDDIIDDDDD") (.split (.split (.split (.split (.split (join "ODDIDGOHOOHOOOHHOOOHHOHH" "OOOOHOOOHODDIIIDGOHHOOHHOHOHHHHIDD") (.split (join "ODDIDGOHOOHOOOHHOOOHHOHHH" "ODGOHHOOOHHHHHOOOHOOHHIDD") (.split (.split (fund "" "OOOOHOOOHODDIIIDGOHHOOHHOHOHHHOHHH") (join "ODDIDGOHOOHOOOHHOOOHHOHHHG" "OOOOHODDIIIDDDGOOOHHOHHOHOOOHHHHO")) (fund "" "ODGOHHIDIIGHOHGHOHOHOHHHOHGOHHHHHHII")))) (.split (.split (join "ODDIDGOHOOHOOOHHOOOHHOHHHO" "OOOOHOOOHODDIIIDGOHHOOHHOHOHHOHHID") (.split (.split (fund "" "ODGOHHOOOHHHHHOOOHOHOOHODDIR") (join "ODDIDGOHOOHOOOHHOOOHHOHH" "ODGOHHOOOHHHHHOOOHOHOOHHIDDDID")) (join "ODDIDGOHOOHOOOHHOO" "OOOOHOOOHOOOOOHOHHHHIDDIDDDIDDI"))) (fund "" "ODGOHHOOOHHHHHOOOHOHH"))) (join "DDDIDGOHOOH" "ODGOHHOOOHHHHHOOOHHIDIDDIDRDDDIIDDDD")) (.split (join "DDDIDGOHOOHHHHHOOHHIDDGOOHH" "ODGOHHIDIIGHOHGHOHOHOHHHOHHHHIDDDDID") (.split (.split (fund "" "ODDDDIIIDGOHHOOHOOOHHOHHHGHOOOHHHHHHII") (.split (join "ODDIDGIDGOHHHOOOOHHHO" "OOODDDGOOOHOHHHOHOHHOOOOHODDIIIIIIDIDI") (.split (fund "" "ODGOHHOOOHHHHHOOOOHODDIIIIDGOHHOHHHHHH") (.split (join "ODDIDGOHOOHOOOHHOOOHHOHOHO" "ODGOHHOOOHHHHHOOOOHOOHHIDDGOOHHIDII") (join "ODDIDGOHOOHOOOHHOOOHHOHOH" "ODGOHHOOOHHHHHOODDDGOOOHHHHHHHODDIII"))))) (join "DDDIDGOHOOHHHHHOOHHHG" "ODGOHHOOOHHHHHOOOOHHIDIIDDID")))) (.split (join "DDDIDGOHOOHHHHHOOHHHG" "ODGOHHOOOHHHHHOOHHIDDDID") (join "ODDIDGIDGOHHHOOOOHHHOOHOHO" "OOODDDGOOOHOHHHOHOHHHODDI")))) (join "DDDIDGOHOOHHHHHOOHHIDD" "ODGOHHOOOHHHHHHIDDDDIDGIDDIDIIRHHOOHOH"))) (.split (.split (join "ODDDDDDIDROOHHOOHOHOHGOHHID" "OOOOHOOOHHHODDIDDIDIDROO") (join "ODDID" "OOODDDGOOOHOHHHOOHHIDDDIDRDDDIIIIDDDIRHOR")) (fund "" "OODDDDIDRDIDDGOOHHHOHHOOHHHOOHHHHI")))))) (join "DDDIDGOHOOHH" "OOOOHHIDIIDDDDDDIDROOHHOOHOOHHIDDD")) (.split (join "DDDIDGO" "ODDDDIIIDGOHHIDIIGHOHOOHHOHHHHHHIDDDDDDIID") (join "ODDIDGIDGOHHHOOOOHO" "OOODDDGOOOHH"))))) (fund "" "OH"))⟩

private abbrev worst := TriplingClockTwelvePriceBank.raiseRule TriplingClockNineWeakPriceBank.rule 9216 19 6
private def test (t : Tile) : Bool :=
  let b : Form := (t.factor*(19+9216*t.seed),t.factor*9216*t.stride)
  let v : Form := (1+486*t.seed,486*t.stride)
  accepts worst t.path b v (3*v.1,3*v.2)
private theorem all_pass : ∀ i,test (tile i)=true := by decide +kernel

private theorem row {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (price : Prices worst V) {B v : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (i : Fin 20) (k : ℕ) (bv : B=19+9216*((tile i).seed+(tile i).stride*k))
    (vv : v=1+486*((tile i).seed+(tile i).stride*k))
    (room : (tile i).factor*B ≤ V B) : P v ↔ P (3*v) := by
  let t:=tile i
  let b : Form := (t.factor*(19+9216*t.seed),t.factor*9216*t.stride)
  let v' : Form := (1+486*t.seed,486*t.stride)
  have eb : value b k=t.factor*B := by dsimp [b,t,value];rw [bv];ring
  have ec : value v' k=v := by dsimp [v',t,value];rw [vv];ring
  have et : value (3*v'.1,3*v'.2) k=3*v := by dsimp [v',t,value];rw [vv];ring
  have paid := TriplingAffinePairRoute.sound hp price below interval t.path b v'
    (3*v'.1,3*v'.2) k (by rw [eb];exact room) (all_pass i)
  rwa [ec,et] at paid

open TriplingClockNineZeroPriceBank
open private contains low middle from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank

private theorem coordinate (k seed stride r s : ℕ)
    (hit : (19+9216*k)%s = r%s)
    (numbers : 0<s ∧ (19+9216*seed)%s=r%s ∧ s / Nat.gcd s 9216=stride ∧ seed<stride) :
    k=seed+stride*(k/stride) := by
  have same : 19+9216*k ≡ 19+9216*seed [MOD s] := hit.trans numbers.2.1.symm
  have short := (Nat.ModEq.add_left_cancel' 19 same).cancel_left_div_gcd numbers.1
  rw [numbers.2.2.1] at short
  change k%stride=seed%stride at short
  rw [Nat.mod_eq_of_lt numbers.2.2.2] at short
  rw [←short,Nat.mod_add_div]

private theorem cover (k : ℕ) : ∃ i : Fin 20,∃ j : ℕ,
    k=(tile i).seed+(tile i).stride*j ∧ (tile i).factor≤band (19+9216*k,0) := by
  let x : Form := (19+9216*k,0)
  by_cases small : contains low x=true
  · have e := (of_decide_eq_true small).1
    refine ⟨0,k/1944,coordinate k 472 1944 4349971 17915904 e (by decide +kernel),?_⟩
    change 2≤band x
    simp only [band,small,ite_true,le_refl]
  by_cases moderate : middle.any (fun r => contains r x)=true
  · have room : 5≤band x := by simp only [band,ite_eq_right small,moderate,ite_true,le_refl]
    obtain ⟨r,mem,h⟩:=List.any_eq_true.mp moderate
    have hit := (of_decide_eq_true h).1
    simp only [middle,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,k/729,coordinate k 544 729 27163 52488 hit (by decide +kernel),room⟩
    · exact ⟨2,k/729,coordinate k 691 729 17227 26244 hit (by decide +kernel),room⟩
    · exact ⟨3,k/2187,coordinate k 791 2187 46531 157464 hit (by decide +kernel),room⟩
    · exact ⟨4,k/19683,coordinate k 1270 19683 366931 11337408 hit (by decide +kernel),room⟩
    · exact ⟨5,k/2187,coordinate k 1513 2187 86995 1259712 hit (by decide +kernel),room⟩
    · exact ⟨6,k/6561,coordinate k 2249 6561 886339 944784 hit (by decide +kernel),room⟩
    · exact ⟨7,k/6561,coordinate k 2971 6561 4705939 7558272 hit (by decide +kernel),room⟩
    · exact ⟨8,k/59049,coordinate k 3056 59049 2654947 4251528 hit (by decide +kernel),room⟩
    · exact ⟨9,k/6561,coordinate k 3248 6561 172891 472392 hit (by decide +kernel),room⟩
    · exact ⟨10,k/6561,coordinate k 4186 6561 786835 7558272 hit (by decide +kernel),room⟩
    · exact ⟨11,k/6561,coordinate k 4598 6561 804691 944784 hit (by decide +kernel),room⟩
    · exact ⟨12,k/6561,coordinate k 6373 6561 5825683 7558272 hit (by decide +kernel),room⟩
    · exact ⟨13,k/59049,coordinate k 10385 59049 27683731 34012224 hit (by decide +kernel),room⟩
    · exact ⟨14,k/59049,coordinate k 22739 59049 5489299 8503056 hit (by decide +kernel),room⟩
    · exact ⟨15,k/59049,coordinate k 29300 59049 2182555 4251528 hit (by decide +kernel),room⟩
    · exact ⟨16,k/177147,coordinate k 67523 177147 10071955 12754584 hit (by decide +kernel),room⟩
    · exact ⟨17,k/531441,coordinate k 226130 531441 17771491 38263752 hit (by decide +kernel),room⟩
    · exact ⟨18,k/531441,coordinate k 424162 531441 6174307 38263752 hit (by decide +kernel),room⟩

  · refine ⟨19,k,?_,?_⟩
    · change k=0+1*k
      omega
    · change 6≤band x
      simp only [band,ite_eq_right small,ite_eq_right moderate,le_refl]

private theorem cofactor {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (price : Prices worst V) {v B : ℕ} (odd : Odd v) (adm : B%9=1)
    (shape : 27*B=1+512*v) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (room : band (B,0)*B≤V B) : P v ↔ P (3*v) := by
  let k:=v/486
  have ov:=Nat.odd_iff.mp odd
  have vk : v=1+486*k := by dsimp only [k];clear * -ov adm shape;omega
  have bk : B=19+9216*k := by clear * -vk shape;omega
  obtain ⟨i,j,c,f⟩:=cover k
  apply row hp price below interval i j (bk.trans (congrArg (fun z => 19+9216*z) c))
    (vk.trans (congrArg (fun z => 1+486*z) c))
  rw [←bk] at f
  exact (Nat.mul_le_mul_right B f).trans room

/-- Every depth-zero, exponent-three clock-nine cofactor satisfies the tripling
comparison at its own clamped rank. -/
theorem comparison {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {v B : ℕ} (odd : Odd v) (adm : B%9=1)
    (shape : 27*B=1+512*v) (below : TriplingAgreementBelowWith (TriplingClockNineZeroPriceBank.rank base) P B) :
    P v ↔ P (3*v) := by
  apply cofactor hp (worst_prices hb) odd adm shape below
    (fun _ pos cost => TriplingClockNineZeroPriceBank.initial_interval hp (TriplingClockNineZeroPriceBank.prices hb) below pos cost)
  apply marked_budget base
  have ov:=Nat.odd_iff.mp odd
  omega

#print axioms comparison
end CollatzConjecture.TriplingClockNineZeroTripling
