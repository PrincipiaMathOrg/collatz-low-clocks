import Collatz.Community.Ledger.RegistryRowZeroWordCount
import Collatz.Community.Ledger.RegistryTiedForwardKernel
import Mathlib.Data.Nat.ModEq

/-! Count successful visits to a periodically permuted finite set, including
an incomplete final period. -/
namespace RowZeroPeriodicLiftCount

open Finset

variable {P : ℕ}

def count (f : ℕ → Fin P) (good : Finset (Fin P)) (start len : ℕ) : ℕ :=
  ((Finset.range len).filter fun j => f (start+j) ∈ good).card

private theorem split (f : ℕ → Fin P) (good : Finset (Fin P)) (start m n : ℕ) :
    count f good start (m+n) = count f good start m + count f good (start+m) n := by
  let E : ℕ ↪ ℕ := ⟨fun j => m+j, fun _ _ h => Nat.add_left_cancel h⟩
  let left := (Finset.range m).filter fun j => f (start+j) ∈ good
  let right := (Finset.range n).filter fun j => f (start+m+j) ∈ good
  have separated : Disjoint left (right.map E) := by
    apply Finset.disjoint_left.mpr
    intro j hJ hK
    obtain ⟨k,_,eq⟩ := Finset.mem_map.mp hK
    have small := Finset.mem_range.mp (Finset.mem_filter.mp hJ).1
    change m+k=j at eq
    omega
  have union : ((Finset.range (m+n)).filter fun j => f (start+j) ∈ good) = left ∪ right.map E := by
    ext j
    constructor
    · intro hit
      obtain ⟨band,yes⟩ := Finset.mem_filter.mp hit
      by_cases lower : j < m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lower,yes⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_map.mpr
        have full := Finset.mem_range.mp band
        refine ⟨j-m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
        · rwa [show start+m+(j-m)=start+j by omega]
        · change m+(j-m)=j
          omega
    · intro found
      rcases Finset.mem_union.mp found with inLeft | inRight
      · obtain ⟨band,yes⟩ := Finset.mem_filter.mp inLeft
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp band).trans_le (Nat.le_add_right ..)),yes⟩
      · obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp inRight
        change m+k=j at eq
        obtain ⟨band,yes⟩ := Finset.mem_filter.mp hk
        have small := Finset.mem_range.mp band
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
        rw [←eq]
        simpa only [Nat.add_assoc] using yes
  unfold count
  rw [union,Finset.card_union_of_disjoint separated,Finset.card_map]

private theorem period_shift (f : ℕ → Fin P) (period : ∀ j, f (j+P)=f j) (q j : ℕ) :
    f (q*P+j)=f j := by
  induction q with
  | zero => simp
  | succ q ih => rw [show (q+1)*P+j=q*P+j+P by ring,period,ih]

private theorem full_one (f : ℕ → Fin P) (good : Finset (Fin P))
    (inj : Set.InjOn f ↑(Finset.range P)) : count f good 0 P=good.card := by
  classical
  have coveredAll : (Finset.range P).image f=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn inj,Finset.card_range,Finset.card_univ,Fintype.card_fin]
  have hitImage : ((Finset.range P).filter fun j => f j ∈ good).image f=good := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      have found : x ∈ (Finset.range P).image f := by rw [coveredAll]; simp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp found
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hx⟩,rfl⟩
  unfold count
  simp only [Nat.zero_add]
  have onVisits : Set.InjOn f ↑((Finset.range P).filter fun j => f j ∈ good) := by
    intro x hx y hy eq
    exact inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 eq
  rw [← Finset.card_image_of_injOn onVisits,hitImage]

private theorem partial_lower (f : ℕ → Fin P) (good : Finset (Fin P))
    (inj : Set.InjOn f ↑(Finset.range P)) {r : ℕ} (small : r ≤ P) :
    good.card-(P-r) ≤ count f good 0 r := by
  classical
  let bad := (Finset.range r).filter fun j => f j ∉ good
  have all : bad.image f ⊆ Finset.univ \ good := by
    intro x hit
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp hit
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have sub : bad.card ≤ P-good.card := by
    have injBad : Set.InjOn f ↑bad := by
      intro j hj k hk eq
      have jb := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have kb := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact inj (Finset.mem_range.mpr (jb.trans_le small)) (Finset.mem_range.mpr (kb.trans_le small)) eq
    have bound := Finset.card_le_card all
    rw [Finset.card_image_of_injOn injBad,Finset.card_sdiff_of_subset (subset_univ good),
      Finset.card_univ,Fintype.card_fin] at bound
    exact bound
  have balance := Finset.card_filter_add_card_filter_not (s:=Finset.range r) (fun j => f j ∈ good)
  rw [Finset.card_range] at balance
  change ((Finset.range r).filter fun j => f j ∈ good).card+bad.card=r at balance
  have goodP : good.card ≤ P := by simpa using Finset.card_le_card (Finset.subset_univ good)
  unfold count
  simp only [Nat.zero_add]
  omega

/-- An incomplete period can lose at most as many successful visits as there
are unvisited positions in that period. -/
theorem lower (f : ℕ → Fin P) (good : Finset (Fin P)) (period : ∀ j, f (j+P)=f j)
    (inj : Set.InjOn f ↑(Finset.range P)) (q r : ℕ) (small : r ≤ P) :
    q*good.card+(good.card-(P-r)) ≤ count f good 0 (q*P+r) := by
  have shift (a b : ℕ) : count f good (a*P) b=count f good 0 b := by
    unfold count
    simp only [period_shift f period,Nat.zero_add]
  have full (k : ℕ) : count f good 0 (k*P)=k*good.card := by
    induction k with
    | zero => simp [count]
    | succ k ih =>
      rw [Nat.succ_mul,split,ih,Nat.zero_add,shift,full_one f good inj,Nat.succ_mul]
  rw [split,full,Nat.zero_add,shift]
  exact Nat.add_le_add_left (partial_lower f good inj small) _

/-- Every full block of residues of an odd affine map is a permutation. -/
def affineVisit (r base stride j : ℕ) : Fin (2^r) :=
  ⟨(base+stride*j)%2^r,Nat.mod_lt _ (by positivity)⟩

theorem odd_affine_lower {r base stride : ℕ} (odd : Odd stride) (good : Finset (Fin (2^r)))
    (q rem : ℕ) (small : rem ≤ 2^r) :
    q*good.card+(good.card-(2^r-rem)) ≤ count (affineVisit r base stride) good 0 (q*2^r+rem) := by
  have per (j : ℕ) : affineVisit r base stride (j+2^r)=affineVisit r base stride j := by
    apply Fin.ext
    change (base+stride*(j+2^r))%2^r=(base+stride*j)%2^r
    rw [Nat.mul_add,←Nat.add_assoc,Nat.add_mul_mod_self_right]
  have inj : Set.InjOn (affineVisit r base stride) ↑(Finset.range (2^r)) := by
    intro x hx y hy eq
    have h : base+stride*x ≡ base+stride*y [MOD 2^r] := congrArg Fin.val eq
    have cop : Nat.Coprime (2^r) stride := (Nat.coprime_two_left.mpr odd).pow_left r
    have reduced := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' base h)
    exact reduced.eq_of_lt_of_lt (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  exact lower _ good per inj q rem small

/-- A half-open physical band contains at least one arithmetic lift per full
block of the modulus. The starting offset is explicit. -/
theorem physical_lifts (lo width residue modulus : ℕ) (positive : 0 < modulus) :
    ∃ start, lo ≤ start ∧ start < lo+modulus ∧
      ∀ j < width/modulus, start+j*modulus < lo+width ∧
        start+j*modulus ≡ residue [MOD modulus] := by
  let offset := (residue%modulus+modulus-lo%modulus)%modulus
  let start := lo+offset
  have offsetBound : offset < modulus := Nat.mod_lt _ positive
  refine ⟨start,by dsimp [start]; omega,by dsimp [start]; omega,?_⟩
  intro j hj
  have next : (j+1)*modulus ≤ width := by
    exact (Nat.mul_le_mul_right modulus (by omega : j+1 ≤ width/modulus)).trans (Nat.div_mul_le_self ..)
  have high : start+j*modulus < lo+width := by
    dsimp only [start]
    rw [Nat.succ_mul] at next
    omega
  refine ⟨high,?_⟩
  change (lo+offset+j*modulus)%modulus=residue%modulus
  rw [Nat.add_mul_mod_self_right]
  simp only [offset,Nat.add_mod_mod]
  have bound := Nat.mod_lt lo positive
  have balance : lo%modulus+(residue%modulus+modulus-lo%modulus)=modulus+residue%modulus := by omega
  rw [← Nat.mod_add_mod, balance,Nat.add_mod,Nat.mod_self,Nat.zero_add]
  simp

#print axioms odd_affine_lower
#print axioms physical_lifts

#print axioms lower
end RowZeroPeriodicLiftCount

/-! Finite odd-affine visitation bounds for actual shortcut parity words. -/
namespace CollatzConjecture.RegistryRowZeroParityVisits

open Finset RegistryPhysicalWords ParityCylinder

private theorem residue_bit (r n : ℕ) : bits r (n%2^r)=bits r n :=
  bits_of_code (parityCode_mod_pow r n)

/-- Each completed binary period realizes all supplied parity words, and the
partial period loses at most its number of missing residue addresses. -/
theorem realized {r base stride : ℕ} (odd : Odd stride) (paths : Finset (List Bool))
    (length : ∀ w ∈ paths, w.length=r) (q rem : ℕ) (lim : rem ≤ 2^r) :
    q*paths.card+(paths.card-(2^r-rem)) ≤
      ((Finset.range (q*2^r+rem)).filter (fun j => bits r (base+stride*j) ∈ paths)).card := by
  classical
  let label : Fin (2^r) → List Bool := fun n => bits r n
  let good := Finset.univ.filter fun n => label n ∈ paths
  have injective : Function.Injective label := by
    intro a b eq
    exact parityCode_residue_injective r (code_of_bits eq)
  have image : good.image label=paths := by
    ext w
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2
    · intro hw
      obtain ⟨n,size,hit⟩ := realizes w
      rw [length w hw] at size hit
      exact Finset.mem_image.mpr ⟨⟨n,size⟩,mem_filter.mpr ⟨mem_univ _,by simpa [label,hit] using hw⟩,hit⟩
  have card : good.card=paths.card := (Finset.card_image_of_injective good injective).symm.trans (congrArg Finset.card image)
  have matched (j : ℕ) : RowZeroPeriodicLiftCount.affineVisit r base stride j ∈ good ↔
      bits r (base+stride*j) ∈ paths := by
    change _ ∈ Finset.univ.filter _ ↔ _
    simp only [mem_filter,mem_univ,true_and]
    change bits r ((base+stride*j)%2^r) ∈ paths ↔ _
    rw [residue_bit]
  have lower := RowZeroPeriodicLiftCount.odd_affine_lower (base:=base) odd good q rem lim
  rw [card] at lower
  unfold RowZeroPeriodicLiftCount.count at lower
  simpa only [Nat.zero_add,matched] using lower

#print axioms realized
end CollatzConjecture.RegistryRowZeroParityVisits

/-! All compatible lifts of a fixed row-zero word in its physical source band. -/
namespace CollatzConjecture.RegistryRowZeroPhysicalLift

open Finset RegistryPhysicalWords ParityCylinder

/-- A row-zero parity word has at least `2^(g+2)/9` physical lifts in the
parent band of index `m+g`. The lift parameters run consecutively. -/
theorem source_lifts {m : ℕ} (six : 6 ≤ m) {w : List Bool} (size : w.length=m)
    (startBits : w.take 6=bits 6 39) (g : ℕ) :
    ∃ origin, ∀ j < 2^(g+2)/9,
      let n := origin+j*(2^m*9)
      2^(m+g+2)-1 ≤ n ∧ n < 2^(m+g+3)-1 ∧ n%576=39 ∧ bits m n=w := by
  obtain ⟨r,small,hit⟩ := realizes w
  rw [size] at small hit
  let P := (2:ℕ)^m
  let width := (2:ℕ)^(m+g+2)
  let lo := width-1
  have pp : 0 < P := by dsimp [P]; positivity
  have cop : Nat.Coprime P 9 := (by decide : Nat.Coprime 2 9).pow_left m
  let phase := Nat.chineseRemainder cop r 3
  obtain ⟨origin,lower,_,next⟩ := RowZeroPeriodicLiftCount.physical_lifts lo width phase.val (P*9) (by positivity)
  refine ⟨origin,?_⟩
  intro j smallJ
  let n := origin+j*(P*9)
  have ratio : width/(P*9)=2^(g+2)/9 := by
    dsimp only [width,P]
    rw [show m+g+2=m+(g+2) by omega,pow_add,Nat.mul_div_mul_left _ _ (by positivity)]
  have full : j < width/(P*9) := by simpa only [ratio] using smallJ
  obtain ⟨upper,hmod⟩ := next j full
  have lowN : lo ≤ n := lower.trans (Nat.le_add_right ..)
  have highN : n < 2^(m+g+3)-1 := by
    have p : 0 < width := by dsimp [width]; positivity
    rw [show m+g+3=(m+g+2)+1 by omega,pow_succ]
    change n < width*2-1
    change n < width-1+width at upper
    omega
  have nP : n ≡ r [MOD P] := (hmod.of_dvd (dvd_mul_right P 9)).trans phase.prop.1
  have n9 : n%9=3 := by
    have hh : n ≡ 3 [MOD 9] := (hmod.of_dvd (dvd_mul_left 9 P)).trans phase.prop.2
    exact hh
  have equalBits : bits m n=w := by
    let rr : Fin (2^m) := ⟨r,small⟩
    have relative : n%2^m=r%2^m := nP
    have residue : n%2^m=r := relative.trans (Nat.mod_eq_of_lt small)
    have eq := (parityCode_eq_iff_mod_eq m (parityCode m rr.val) rr rfl n).mpr residue
    exact (bits_of_code eq).trans hit
  have sixeq : bits 6 n=bits 6 39 :=
    (take_bits six).symm.trans ((congrArg (List.take 6) equalBits).trans startBits)
  have n64 : n%64=39 :=
    (parityCode_eq_iff_mod_eq 6 _ ⟨39,by decide⟩ rfl n).mp (code_of_bits sixeq)
  have shape : n=39+64*(n/64) := by have div := Nat.mod_add_div n 64; omega
  have divisible : (n/64)%9=0 := by
    have mod : (39+64*(n/64))%9=3 := (congrArg (·%9) shape).symm.trans n9
    rw [Nat.add_mod,Nat.mul_mod] at mod
    norm_num at mod
    omega
  have rem : n%576=39 := by
    have div := Nat.mod_add_div (n/64) 9
    have shaped : n=39+(n/64/9)*576 := by omega
    conv_lhs => rw [shaped,Nat.add_mul_mod_self_right]
  exact ⟨lowN,highN,rem,equalBits⟩

#print axioms source_lifts
end CollatzConjecture.RegistryRowZeroPhysicalLift

/-! Prefix and terminal slope conditions that guarantee literal binary
horizon liveness for every final unprescribed parity suffix. -/
namespace CollatzConjecture.RegistryRowZeroLiftLiveness

open Function FullHorizonOccupancy RegistryPhysicalWords
open private at_most_halves from Collatz.Community.Ledger.RegistryTiedForwardKernel

/-- The first word keeps all of its prefixes above the starting value. -/
def PrefixOK (w : List Bool) : Prop :=
  ∀ i ≤ w.length, 2^i ≤ 3^((w.take i).count true)

/-- The second word keeps the combined prefixes above the starting value and
reserves enough slope for `extra` final arbitrary shortcuts. -/
def TailOK (w v : List Bool) (extra : ℕ) : Prop :=
  (∀ i ≤ v.length, 2^(w.length+i) ≤ 3^(w.count true+(v.take i).count true)) ∧
  2^(w.length+v.length+extra) ≤ 3^(w.count true+v.count true)

private theorem affine_lower {i d n : ℕ} (slope : 2^(i+d) ≤ shortcutSlope i n) :
    2^d*n ≤ shortcutStep^[i] n := by
  have mul := shortcutSlope_mul_le_shortcutIterate i n
  rw [pow_add] at slope
  have left := (Nat.mul_le_mul_right n slope).trans mul
  rw [Nat.mul_assoc] at left
  exact Nat.le_of_mul_le_mul_left left (by positivity)

/-- Two actual words meeting the leading floors and terminal reserve keep the
source live at its original inclusive bit horizon. -/
theorem live_of_words {m r extra n : ℕ} {w v : List Bool} (pos : 0 < n)
    (size : n.log2+1 ≤ m+r+extra) (first : bits m n=w)
    (second : bits r (shortcutStep^[m] n)=v) (pre : PrefixOK w) (tail : TailOK w v extra) : Live n := by
  have firstLength : w.length=m := by rw [←first,bits_length]
  have secondLength : v.length=r := by rw [←second,bits_length]
  have firstOdds : w.count true=shortcutOddCount m n := by rw [←first,bits_count]
  have secondOdds : v.count true=shortcutOddCount r (shortcutStep^[m] n) := by rw [←second,bits_count]
  have before (i : ℕ) (hi : i ≤ m) : n ≤ shortcutStep^[i] n := by
    have ht := pre i (by rwa [firstLength])
    rw [←first,prefix_count hi] at ht
    simpa using affine_lower (n:=n) (i:=i) (d:=0) (by simpa [shortcutSlope_eq_three_pow] using ht)
  have middle (i : ℕ) (hi : i ≤ r) : n ≤ shortcutStep^[m+i] n := by
    have ht := tail.1 i (by rwa [secondLength])
    rw [firstLength,firstOdds,←second,prefix_count hi,←shortcutOddCount_add] at ht
    simpa using affine_lower (n:=n) (i:=m+i) (d:=0) (by simpa [shortcutSlope_eq_three_pow] using ht)
  have endGain : 2^extra*n ≤ shortcutStep^[m+r] n := by
    have ht := tail.2
    rw [firstLength,secondLength,firstOdds,secondOdds,←shortcutOddCount_add] at ht
    exact affine_lower (by simpa only [shortcutSlope_eq_three_pow] using ht)
  refine ⟨pos,?_⟩
  intro i clock
  by_cases atHead : i ≤ m
  · exact before i atHead
  by_cases atTail : i ≤ m+r
  · rw [show i=m+(i-m) by omega]
    exact middle (i-m) (by omega)
  have after : i-(m+r) ≤ extra := by omega
  have fall := at_most_halves (i-(m+r)) (shortcutStep^[m+r] n)
  rw [←iterate_add_apply,show i-(m+r)+(m+r)=i by omega] at fall
  have scaled := fall.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) after))
  exact Nat.le_of_mul_le_mul_left (endGain.trans scaled) (by positivity)

#print axioms live_of_words
end CollatzConjecture.RegistryRowZeroLiftLiveness

/-! Apply the binary-word occupancy bound to distinct live row-zero parents. -/
namespace CollatzConjecture.RegistryRowZeroLiveLiftCount

open Function Finset RegistryPhysicalWords RegistryRowZeroWordCount
open RegistryRowZeroLiftLiveness

noncomputable def wordBand (L m : ℕ) (w : List Bool) : Finset ℕ := by
  classical
  exact (rowZeroBand L).filter fun B => bits m (4*B-1)=w

private theorem physical_parent {n : ℕ} (phase : n%576=39) :
    4*((n+1)/4)-1=n ∧ ((n+1)/4)%144=10 := by
  have div := Nat.mod_add_div n 576
  have form : (n+1)/4=10+144*(n/576) := by omega
  constructor
  · omega
  · rw [form,Nat.add_mul_mod_self_left]

private theorem parent_band {L B n : ℕ} (pair : 4*B-1=n)
    (lo : 2^(L+2)-1 ≤ n) (hi : n < 2^(L+3)-1) : 2^L ≤ B ∧ B < 2^(L+1) := by
  rw [pow_add] at lo
  rw [show L+3=L+1+2 by omega,pow_add] at hi
  norm_num at lo hi
  omega

/-- Final continuation words with the required terminal reserve certify
literal live parents. This is a lower count for one exact physical word. -/
theorem lift_per_word {m g r : ℕ} (six : 6 ≤ m) (gap : 3 ≤ g) (clock : r ≤ g+1)
    {w : List Bool} (wordSize : w.length=m) (first : w.take 6=bits 6 39) (initial : PrefixOK w)
    (good : Finset (List Bool))
    (choose : ∀ v ∈ good, v.length=r ∧ TailOK w v (g+3-r)) :
    let k := (2:ℕ)^(g+2)/9
    (k/2^r)*good.card+(good.card-(2^r-k%2^r)) ≤ (wordBand (m+g) m w).card := by
  classical
  dsimp only
  obtain ⟨origin,candidates⟩ := RegistryRowZeroPhysicalLift.source_lifts six wordSize first g
  let k := (2:ℕ)^(g+2)/9
  let y := fun j : ℕ => origin+j*(2^m*9)
  let B := fun j : ℕ => (y j+1)/4
  let top := shortcutStep^[m] origin
  let rate := shortcutSlope m origin*9
  have oddRate : Odd rate := by
    unfold rate
    rw [shortcutSlope_eq_three_pow]
    have p : Odd ((3:ℕ)^shortcutOddCount m origin) := (show Odd (3:ℕ) by decide).pow
    exact p.mul (by decide)
  have stepEq (j : ℕ) : shortcutStep^[m] (y j)=top+rate*j := by
    dsimp only [y,top,rate]
    rw [show origin+j*(2^m*9)=origin+2^m*(9*j) by ring,shortcutIterate_add_pow]
    ring
  let credits := (Finset.range k).filter fun j => bits r (top+rate*j) ∈ good
  have quotient : (k/2^r)*2^r+k%2^r=k := by
    calc
      _ = k%2^r+2^r*(k/2^r) := by ac_rfl
      _ = _ := Nat.mod_add_div ..
  have many := RegistryRowZeroParityVisits.realized (base:=top) oddRate good
    (fun v hv => (choose v hv).1) (k/2^r) (k%2^r) (Nat.mod_lt _ (by positivity)).le
  rw [quotient] at many
  change (k/2^r)*good.card+(good.card-(2^r-k%2^r)) ≤ credits.card at many
  have cover : credits.image B ⊆ wordBand (m+g) m w := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have bound := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have picks := (Finset.mem_filter.mp hj).2
    obtain ⟨lo,hi,profile,wordHit⟩ := candidates j bound
    change y j%576=39 at profile
    have physical : 4*B j-1=y j ∧ B j%144=10 := physical_parent profile
    have bounds := parent_band (L:=m+g) (B:=B j) (n:=y j) physical.1 lo hi
    have big : 154 ≤ B j := by
      have p : (2:ℕ)^8 ≤ 2^(m+g) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ((by decide : 154 ≤ (2:ℕ)^8).trans p).trans bounds.1
    have pos : 0 < y j := by omega
    have lengthBound : (y j).log2+1 ≤ m+r+(g+3-r) := by
      have hiY : y j < 2^(m+g+3)-1 := hi
      have hh : (y j).log2 < m+g+3 := (Nat.log2_lt pos.ne').mpr (hiY.trans_le (Nat.sub_le ..))
      omega
    have actualWord : bits m (y j)=w := wordHit
    have extraWord : bits r (shortcutStep^[m] (y j))=bits r (top+rate*j) := by rw [stepEq]
    have healthy := live_of_words pos lengthBound actualWord extraWord initial (choose _ picks).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr bounds,big,physical.2,?_⟩,?_⟩
    · rw [show 4*B j-1=y j from physical.1]
      exact healthy
    · rw [show 4*B j-1=y j from physical.1]
      exact actualWord
  have injective : Set.InjOn B ↑credits := by
    intro i hi j hj equal
    have profile₁ := (candidates i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.2.1
    have profile₂ := (candidates j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).2.2.1
    have h₁ : 4*B i-1=y i := (physical_parent profile₁).1
    have h₂ : 4*B j-1=y j := (physical_parent profile₂).1
    have same : y i=y j := h₁.symm.trans (equal ▸ h₂)
    have products : i*(2^m*9)=j*(2^m*9) := Nat.add_left_cancel same
    exact Nat.eq_of_mul_eq_mul_right (by positivity) products
  have cards := Finset.card_le_card cover
  rw [Finset.card_image_of_injOn injective] at cards
  exact many.trans cards

#print axioms lift_per_word
end CollatzConjecture.RegistryRowZeroLiveLiftCount

/-! Distinct complete prefix words over the same core give disjoint physical
row-zero lifts. All choices of the tail length use the same core positions. -/
namespace CollatzConjecture.RegistryRowZeroCoreFiber

open Finset RegistryPhysicalWords RegistryRowZeroWordCount RegistryRowZeroLiveLiftCount

noncomputable def label (pre q B : ℕ) : List Bool := (bits (pre+q) (4*B-1)).drop pre

private theorem label_of_word {pre q m B : ℕ} {w : List Bool} (size : pre+q ≤ m)
    (word : bits m (4*B-1)=w) : label pre q B=(w.drop pre).take q := by
  unfold label
  rw [List.take_drop,←word,take_bits size]

/-- A sum of certified lift weights for one core is bounded by its actual
physical fiber, with the original row-zero parent set. -/
theorem lower_fiber {L pre q m : ℕ} {core : List Bool} (size : pre+q ≤ m)
    (words : Finset (List Bool)) (weight : List Bool → ℕ)
    (sameCore : ∀ w ∈ words, (w.drop pre).take q=core)
    (weighted : ∀ w ∈ words, weight w ≤ (wordBand L m w).card) :
    (∑ w ∈ words, weight w) ≤ ((rowZeroBand L).filter fun B => label pre q B=core).card := by
  classical
  have sep : (words : Set (List Bool)).PairwiseDisjoint (wordBand L m) := by
    intro u _ v _ ne
    refine Finset.disjoint_left.mpr ?_
    intro B hu hv
    have lhs := (Finset.mem_filter.mp hu).2
    have rhs := (Finset.mem_filter.mp hv).2
    exact ne (lhs.symm.trans rhs)
  have cover : words.biUnion (wordBand L m) ⊆ (rowZeroBand L).filter (fun B => label pre q B=core) := by
    intro B h
    obtain ⟨w,wmem,entry⟩ := Finset.mem_biUnion.mp h
    obtain ⟨row,word⟩ := Finset.mem_filter.mp entry
    exact Finset.mem_filter.mpr ⟨row,(label_of_word size word).trans (sameCore w wmem)⟩
  calc
    _ ≤ ∑ w ∈ words, (wordBand L m w).card := Finset.sum_le_sum weighted
    _ = (words.biUnion (wordBand L m)).card := (Finset.card_biUnion sep).symm
    _ ≤ _ := Finset.card_le_card cover

#print axioms lower_fiber
end CollatzConjecture.RegistryRowZeroCoreFiber

/-! Sum physical-lift lower bounds from valid head/tail splices of one core. -/
namespace CollatzConjecture.RegistryRowZeroWeightedSplice

open Finset RegistryRowZeroLiveLiftCount RegistryRowZeroCoreFiber RegistryRowZeroWordCount

/-- Distinct head and tail choices with one fixed core give disjoint
physical row-zero inputs. The weight is the proved lift count of each word. -/
theorem lower_bound {L m pre q : ℕ} {core : List Bool} (room : pre+q ≤ m)
    (coreLength : core.length=q) (heads : Finset (List Bool))
    (tails : List Bool → Finset (List Bool)) (weight : List Bool → List Bool → ℕ)
    (headLength : ∀ head ∈ heads, head.length=pre)
    (enough : ∀ head ∈ heads, ∀ tail ∈ tails head,
      weight head tail ≤ (wordBand L m (head++core++tail)).card) :
    (∑ head ∈ heads, ∑ tail ∈ tails head, weight head tail) ≤
      ((rowZeroBand L).filter fun B => label pre q B=core).card := by
  classical
  let assembled := fun head => (tails head).image (fun tail => head++core++tail)
  have separate : (heads : Set (List Bool)).PairwiseDisjoint assembled := by
    intro a ha b hb diff
    apply Finset.disjoint_left.mpr
    intro w left right
    obtain ⟨x,_,ex⟩ := Finset.mem_image.mp left
    obtain ⟨y,_,ey⟩ := Finset.mem_image.mp right
    apply diff
    have equality := congrArg (List.take pre) (ex.trans ey.symm)
    have head_at (p t : List Bool) (size : p.length=pre) : (p++core++t).take pre=p := by
      rw [←size,List.append_assoc,List.take_left]
    rwa [head_at a x (headLength a ha),head_at b y (headLength b hb)] at equality
  have coreMatch : ∀ w ∈ heads.biUnion assembled, (w.drop pre).take q=core := by
    intro w hit
    obtain ⟨head,hh,found⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨tail,_,rfl⟩ := Finset.mem_image.mp found
    rw [←headLength head hh,←coreLength,List.append_assoc,List.drop_left,List.take_left]
  let gain := fun w : List Bool => (wordBand L m w).card
  calc
    _ ≤ ∑ head ∈ heads, ∑ tail ∈ tails head, gain (head++core++tail) := by
      exact Finset.sum_le_sum (fun head hh => Finset.sum_le_sum (enough head hh))
    _ = ∑ head ∈ heads, ∑ w ∈ assembled head, gain w := by
      apply Finset.sum_congr rfl
      intro head hh
      symm
      apply Finset.sum_image
      intro a _ b _ eq
      exact List.append_cancel_left eq
    _ = ∑ w ∈ heads.biUnion assembled, gain w := (Finset.sum_biUnion separate).symm
    _ ≤ _ := RegistryRowZeroCoreFiber.lower_fiber room _ gain coreMatch (by intros; rfl)

#print axioms lower_bound
end CollatzConjecture.RegistryRowZeroWeightedSplice
