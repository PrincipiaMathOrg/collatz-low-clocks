import Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
import Collatz.Community.Ledger.OriginalSparseSourcePair
import Collatz.Community.Ledger.OriginalGapTwoMeetingDescent
import Collatz.Community.Ledger.OriginalRelayClockSeparation

/-! # Ordinary relay meetings on the original joint sparse progression

The seven-step shared-source head is noncontracting. Its next h odd steps
cover the dyadic precision needed for any prescribed terminal relay list
of duration J whenever 2^(h+J) ≤ 3^h. The full-horizon construction can
therefore preserve the whole list and both literal sparse memberships. -/
namespace CollatzConjecture.OriginalSparseGapRelayMeetings

open Function FullHorizonOccupancy
open TriplingProfile214ThickOriginalS (T)
open OriginalPairSparseInheritance (B C Y coordinates both_of_live)
open OriginalSinglePairReduction (upper)
open OriginalGapTwoMeetingDescent (physical)
open RelayTowerWords (Hop Accept elapsed)
open TowerClockChart (FirstPair)
open TriplingMersenneSupport (S)
open private seven_prefix odd_slope from Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
open private two_order from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private linear_class division_class from Collatz.Community.Ledger.TowerDescentPlacement
open private power_gain from Collatz.Community.Ledger.OriginalRelayClockSeparation

/-- One exact dyadic class on the physical parameter chooses an entire
post-exit list at the given height. -/
theorem address (xs : List Hop) (g : ℕ) :
    let J:=elapsed xs+2
    ∃ r<2^(g+J), ∀ u, (∃ w, physical u+3=2^(g+3)*w ∧
      Accept xs (3^(g+1)*w)) ↔ u ≡ r [MOD 2^(g+J)] := by
  let J:=elapsed xs+2
  obtain ⟨s,_,phase⟩:=RelayTowerWords.single_class xs
  obtain ⟨t,_,pull⟩:=linear_class (p:=2^J) (a:=3^(g+1)) (b:=0) (t:=s)
    (by positivity) ((by decide : Nat.Coprime 2 3).pow _ _)
  have accept (w : ℕ) : Accept xs (3^(g+1)*w) ↔ w ≡ t [MOD 2^J] := by
    rw [phase];simpa only [Nat.zero_add] using pull w
  obtain ⟨r,rp,key⟩:=division_class (a:=3^23) (b:=82782038608) (d:=2^g) (m:=2^J) (s:=t)
    (by positivity) (by positivity) (by rw [←pow_add];exact (by decide : Nat.Coprime 2 3).pow _ _)
  rw [←pow_add] at rp key
  refine ⟨r,rp,fun u => ?_⟩
  rw [←key u];apply exists_congr;intro w
  have a : physical u+3=8*(3^23*u+82782038608) := by unfold physical;omega
  rw [a,pow_add (2:ℕ) g 3,show 2^g*2^3*w=8*(2^g*w) by ring,accept]
  simp only [Nat.mul_right_inj (by decide : (8:ℕ)≠0)]

/-- The extra J dyadic bits are affordable even if all J steps after
the long odd run are halvings. -/
theorem reserve {h J u w : ℕ} (start : physical u+3=2^h*w) (credit : 2^(h+J)≤3^h) :
    ∀ i≤7+h+J, 2^i≤ shortcutSlope i (Y u) := by
  let y:=T^[7] (Y u)
  have div : 2^h∣y+1 := by
    use w;dsimp only [y];rw [OriginalSparseGapMeetingRealization.seventh];exact start
  have oddpart (j : ℕ) (short : j≤h) : shortcutSlope j y=3^j :=
    odd_slope (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 short).trans div))
  intro i limit
  by_cases early : i≤7
  · exact seven_prefix u i early
  by_cases within : i≤7+h
  · let j:=i-7
    rw [show i=7+j by dsimp only [j];omega,pow_add,shortcutSlope_add]
    change 2^7*2^j≤ shortcutSlope 7 (Y u)*shortcutSlope j y
    rw [oddpart j (by dsimp only [j];omega)]
    exact Nat.mul_le_mul (seven_prefix u 7 le_rfl) (Nat.pow_le_pow_left (by decide) j)
  · have gain : 2^(7+(h+J))≤ shortcutSlope (7+h) (Y u) := by
      rw [pow_add,shortcutSlope_add]
      change 2^7*2^(h+J)≤ shortcutSlope 7 (Y u)*shortcutSlope h y
      rw [oddpart h le_rfl];exact Nat.mul_le_mul (seven_prefix u 7 le_rfl) credit
    have monotone : shortcutSlope (7+h) (Y u)≤ shortcutSlope i (Y u) := by
      let j:=i-(7+h)
      rw [show i=(7+h)+j by dsimp only [j];omega,shortcutSlope_add (7+h) j]
      exact Nat.le_mul_of_pos_right _ (shortcutSlope_pos _ _)
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : i≤7+(h+J))).trans (gain.trans monotone)

private theorem sparse_lift {g J r w : ℕ} (start : physical r+3=2^(g+3)*w)
    (credit : 2^(g+3+J)≤3^(g+3)) (D : ℕ) :
    ∃ u>D, u ≡ r [MOD 2^(g+J)] ∧ S (B u) ∧ S (C u) := by
  let q:=396718580736*2^(g+J)
  have qp : 0<q := by dsimp only [q];positivity
  have ord : q.factorization 2=7+(g+3)+J := by
    dsimp only [q]
    rw [Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,two_order,
      Nat.factorization_pow_self (by decide : Nat.Prime 2)];omega
  have all : ∀ i≤q.factorization 2, 2^i≤ shortcutSlope i (Y r) := by rw [ord];exact reserve start credit
  obtain ⟨k,large,growth⟩:=exists_odd_tail_length ((Y r+2*q).log2+1) D
  obtain ⟨t,lower,_,live⟩:=witness_window (Y r) q k qp all growth
  let u:=r+2^(g+J)*t
  have e : Y u=Y r+q*t := by dsimp only [Y,u,q];ring
  have both:=both_of_live u (e ▸ live)
  have kt : k<t := Nat.lt_two_pow_self.trans_le lower
  have le:=Nat.le_mul_of_pos_left t (by positivity : 0<(2:ℕ)^(g+J))
  exact ⟨u,by dsimp only [u];omega,by dsimp only [u];exact Nat.add_mul_mod_self_left _ _ _,both⟩

private theorem prepend_pair {x y p lo hi J z : ℕ} (jp : 0<J)
    (l : T^[p] x=lo) (r : T^[p] y=hi) (hit : FirstPair lo hi J z) :
    FirstPair x y (p+J) z := by
  have low (j : ℕ) : T^[j+p] x=T^[j] lo := by rw [iterate_add_apply,l]
  have high (j : ℕ) : T^[j+p] y=T^[j] hi := by rw [iterate_add_apply,r]
  refine ⟨by rw [Nat.add_comm,low];exact hit.lower,by rw [Nat.add_comm,high];exact hit.upper,?_⟩
  intro i early eqn
  have tied : T^[(J-1)+p] x=T^[(J-1)+p] y := by
    rw [show (J-1)+p=((J-1)+p-i)+i by omega,iterate_add_apply,iterate_add_apply,eqn]
  rw [low,high] at tied
  exact hit.earlier _ (by omega) tied

private theorem swapped {x y J z : ℕ} (hit : FirstPair x y J z) : FirstPair y x J z :=
  ⟨hit.upper,hit.lower,fun i hi=>Ne.symm (hit.earlier i hi)⟩

/-- Both original parents reach the exact post-exit meeting. -/
theorem meetings {xs : List Hop} {g u w : ℕ} (nonempty : xs≠[])
    (wp : 0<w) (start : physical u+3=2^(g+3)*w) (accept : Accept xs (3^(g+1)*w)) :
    let J:=elapsed xs+2
    ∃ z, FirstPair (B u) (upper (B u)) (26+(g+3)+J) z ∧
      FirstPair (C u) (upper (C u)) (11+(g+3)+J) z := by
  let J:=elapsed xs+2
  obtain ⟨z,tower⟩:=IteratedTowerMeetings.direct nonempty accept
  obtain ⟨l,r⟩:=OriginalGapTwoMeetingDescent.endpoints wp start
  have atGap:=prepend_pair (by dsimp only [J];omega : 0<J) l r tower.gap
  have large:=(OriginalSparseSourcePair.original_gap u).1
  simp only [Prod.mk.injEq] at large
  let t:=908444868+1033121304*u
  have lower : 91+729*t=physical u+2 := by dsimp only [physical,t];omega
  have high : 89+729*t=physical u := by dsimp only [physical,t];omega
  have coord : C u=8*(31+256*t)+2 := by rw [(coordinates u).2.1];dsimp only [t];omega
  have small:=(OriginalSparseSourcePair.shared_gap t).1
  simp only [Prod.mk.injEq] at small
  rw [←coord,lower,high] at small
  rw [lower,high] at large
  exact ⟨z,by simpa only [Nat.add_assoc] using prepend_pair (by omega) large.1 large.2 (swapped atGap),
    by simpa only [Nat.add_assoc] using prepend_pair (by omega) small.1 small.2 (swapped atGap)⟩

/-- When the parent is large relative to the exhibited time, this gives
the unique pair of independent clocks throughout its entire summed budget. -/
private theorem minimum {b K z : ℕ} (hit : FirstPair b (upper b) K z) (big : 2*3^(2*K)<b)
    (i j : ℕ) (lim : i+j≤2*K) : T^[i] b=T^[j] (upper b) ↔ i=K ∧ j=K := by
  constructor
  · intro met
    have bound:= (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show max i j≤2*K by omega))).trans_lt big
    have same:=(OriginalMeetingClockDichotomy.short_meeting bound met).1
    subst j
    have eqn : i=K := by by_contra ne;exact hit.earlier i (by omega) met
    exact ⟨eqn,eqn⟩
  · rintro ⟨rfl,rfl⟩;exact hit.lower.trans hit.upper.symm

/-- Every nonempty prescribed relay list occurs cofinally on the original
row-12210 to row-262 return at each height that pays for its dyadic precision.
Both parents are genuinely sparse. Both attained clocks are uniquely minimal
even when the two endpoint clocks may be chosen independently. -/
theorem cofinal {xs : List Hop} (nonempty : xs≠[]) (h : ℕ)
    (fit : 2*(elapsed xs+2)≤h) (D : ℕ) :
    let J:=elapsed xs+2
    ∃ u>D, ∃ w z, Odd w ∧ physical u+3=2^h*w ∧ Accept xs (3^(h-2)*w) ∧
      S (B u) ∧ S (C u) ∧
      FirstPair (B u) (upper (B u)) (26+h+J) z ∧
      FirstPair (C u) (upper (C u)) (11+h+J) z ∧
      (∀ i j, i+j≤2*(26+h+J) → (T^[i] (B u)=T^[j] (upper (B u)) ↔ i=26+h+J ∧ j=26+h+J)) ∧
      (∀ i j, i+j≤2*(11+h+J) → (T^[i] (C u)=T^[j] (upper (C u)) ↔ i=11+h+J ∧ j=11+h+J)) := by
  let g:=h-3
  let J:=elapsed xs+2
  have gh : g+3=h := by dsimp only [g];omega
  have ex : g+1=h-2 := by omega
  obtain ⟨r,_,key⟩:=address xs g
  obtain ⟨w,form,_⟩:=(key r).mpr (Nat.ModEq.refl _)
  have credit : 2^(g+3+J)≤3^(g+3) := gh ▸ power_gain fit
  obtain ⟨u,far,coord,sB,sC⟩:=sparse_lift form credit (D+2*3^(2*(26+h+J)))
  obtain ⟨v,mass,hit⟩:=(key u).mpr coord
  have odd := RelayTowerWords.odd_source hit
  have oddv : Odd v := by
    rw [Nat.mul_mod,show 3^(g+1)%2=1 by simp [Nat.pow_mod],Nat.one_mul,Nat.mod_mod] at odd
    exact Nat.odd_iff.mpr odd
  obtain ⟨z,firstB,firstC⟩:=meetings nonempty oddv.pos mass hit
  rw [gh] at firstB firstC mass
  rw [ex] at hit
  have cb:= (coordinates u).1
  have cc:= (coordinates u).2.1
  have capB : 2*3^(2*(26+h+J))<B u := by omega
  have capC : 2*3^(2*(11+h+J))<C u := by
    have le:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show 2*(11+h+J)≤2*(26+h+J) by omega))
    omega
  exact ⟨u,by omega,v,z,oddv,mass,hit,sB,sC,firstB,firstC,minimum firstB capB,minimum firstC capC⟩

#print axioms address
#print axioms reserve
#print axioms meetings
#print axioms cofinal
end CollatzConjecture.OriginalSparseGapRelayMeetings
