import Collatz.Community.Ledger.RelayTowerWords
import Collatz.Community.Ledger.ShortSevenTowerChart

/-!
# Exact independent meeting clocks for arbitrary finite tower relays

Both original tower pairs follow any prescribed nonempty relay list and
first meet two steps after its last odd run. In a large enough grade every
list is realized at many distinct prices in the original physical interval.
All three orbits stay above the original parent up to the first meeting.
-/
namespace CollatzConjecture.IteratedTowerMeetings

open Function
open RelayTowerWords (Hop Head Accept elapsed)
open TriplingProfile214ThickOriginalS (T worst_halvings)
open TowerClockChart (FirstPair Both)
open CanonicalTowerMeetings (SumOptimal)

private theorem relay {h : Hop} {c v : ℕ} (pv : 0<v)
    (edge : h.head.left*c+h.head.bias=2^h.clock*v) :
    T^[h.clock] (c-1)=3*(h.output*v)-1 ∧ T^[h.clock] (3*c-1)=h.output*v-1 ∧
    T^[h.clock] (9*c-1)=h.output*v-1 := by
  obtain ⟨hd,n⟩:=h
  cases hd with
  | six =>
    have e:=ShortCanonicalTowerChart.relay (c:=c) pv (by simpa [Head.left,Head.bias,Hop.clock,Head.width] using edge)
    simpa only [Hop.clock,Head.width,Hop.output,Head.rise,show 3^(n+3)*v=3*(3^(n+2)*v) by ring] using e
  | seven =>
    have e:=ShortSevenTowerChart.relay_values (c:=c) pv (by simpa [Head.left,Head.bias,Hop.clock,Head.width] using edge)
    simpa only [Hop.clock,Head.width,Hop.output,Head.rise,show 3^(n+2)*v=3*(3^(n+1)*v) by ring] using e

private theorem swap_delay {x y d p j z : ℕ} (pos : 0<j)
    (low : T^[p] x=3*d-1) (upper : T^[p] y=d-1) (hit : FirstPair (d-1) (3*d-1) j z) :
    FirstPair x y (p+j) z := by
  have lo (u : ℕ) : T^[u+p] x=T^[u] (3*d-1) := by rw [iterate_add_apply,low]
  have up (u : ℕ) : T^[u+p] y=T^[u] (d-1) := by rw [iterate_add_apply,upper]
  refine ⟨by rw [Nat.add_comm p j,lo];exact hit.upper,
    by rw [Nat.add_comm p j,up];exact hit.lower,?_⟩
  intro i hi eqn
  have before : T^[(j-1)+p] x=T^[(j-1)+p] y := by
    rw [show j-1+p=(j-1+p-i)+i by omega,iterate_add_apply,iterate_add_apply,eqn]
  rw [lo,up] at before
  exact hit.earlier _ (by omega) before.symm

private theorem terminal {c : ℕ} (phase : c%4=3) :
    FirstPair (c-1) (3*c-1) 2 ((3*c-1)/4) := by
  have e:=ShortCanonicalTowerChart.finish (x:=3*c-1) (y:=c-1) (p:=0) (n:=0) (a:=c)
    (by omega) (by simp) (by simp) (by simpa using phase)
  simp only [pow_zero,Nat.one_mul,Nat.zero_add] at e
  exact ⟨e.upper,e.lower,fun i lim => Ne.symm (e.earlier i lim)⟩

private theorem meeting {xs : List Hop} {c : ℕ} (hit : Accept xs c) :
    ∃ z, FirstPair (c-1) (3*c-1) (elapsed xs+2) z ∧
      (xs≠[] → FirstPair (c-1) (9*c-1) (elapsed xs+2) z) := by
  induction xs generalizing c with
  | nil => exact ⟨_,terminal hit,fun h => False.elim (h rfl)⟩
  | cons h hs ih =>
    obtain ⟨v,p,edge,later⟩:=hit
    obtain ⟨z,e,_⟩:=ih later
    obtain ⟨lo,adj,gap⟩:=relay p edge
    have exact_time : elapsed (h::hs)+2=h.clock+(elapsed hs+2) := by simp [elapsed,Nat.add_assoc]
    rw [exact_time]
    exact ⟨z,swap_delay (by omega) lo adj e,fun _ => swap_delay (by omega) lo gap e⟩

/-- Both physical pairs have the same first synchronized clock. -/
theorem direct {xs : List Hop} {c : ℕ} (nonempty : xs≠[]) (hit : Accept xs c) :
    ∃ z, Both c (elapsed xs+2) z := by
  obtain ⟨z,adj,gap⟩:=meeting hit
  exact ⟨z,adj,gap nonempty⟩

theorem optimal {xs : List Hop} {c : ℕ} (nonempty : xs≠[]) (hit : Accept xs c)
    (large : 3^(2*(elapsed xs+2))≤c) :
    SumOptimal c 3 (elapsed xs+2) ∧ SumOptimal c 9 (elapsed xs+2) := by
  obtain ⟨_,e⟩:=direct nonempty hit
  constructor
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (e.adjacent.lower.trans e.adjacent.upper.symm) e.adjacent.earlier lim
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (e.gap.lower.trans e.gap.upper.symm) e.gap.earlier lim

private theorem floor_room {B k n r w J : ℕ} (loc : TowerClockPlacement.Placed B k n r w)
    (time : 2*J≤k) : 2^J*B<3^(k+2)*w-1 := by
  obtain ⟨a,ka⟩:=Nat.exists_eq_add_of_le time
  have factor : 2^J*2^k≤3^k := by
    rw [ka,pow_add,pow_add,pow_mul,pow_mul]
    calc _ = (2*2^2)^J*2^a := by rw [mul_pow];ring
         _ ≤ (3^2)^J*3^a := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) J)
           (Nat.pow_le_pow_left (by decide) a)
  have above:=Nat.mul_lt_mul_of_pos_left loc.above (by positivity : 0<(2:ℕ)^J)
  have scaled : 2^J*B<8*((2^J*2^k)*w) := by convert above using 1;ring
  have enough := scaled.trans_le (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right w factor))
  rw [pow_add (3:ℕ) k 2,show 3^k*3^2*w=9*(3^k*w) by ring]
  omega

structure Window (B k w : ℕ) (xs : List Hop) : Prop where
  unit : w%3=1
  odd : w%2=1
  above : B<8*(2^k*w)
  below : 4*(2^k*w)≤B
  accepted : Accept xs (3^(k+2)*w)
  first : ∃ z, Both (3^(k+2)*w) (elapsed xs+2) z
  independent : SumOptimal (3^(k+2)*w) 3 (elapsed xs+2) ∧
    SumOptimal (3^(k+2)*w) 9 (elapsed xs+2)
  floor : ∀ i≤elapsed xs+2, ∀ K∈({1,3,9} : Finset ℕ), B<T^[i] (K*(3^(k+2)*w)-1)

/-- Uniform in the entire relay list. For each list fitting the clock
budget, at least 2^k cofactor prices have exactly that itinerary at B. -/
theorem many {xs : List Hop} {B k : ℕ} (nonempty : xs≠[])
    (time : 2*(elapsed xs+2)≤k) (room : 2^(3*k+60)≤B) :
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<2^k, Window B k (f i) xs := by
  obtain ⟨s,_,criterion⟩:=RelayTowerWords.single_class xs
  obtain ⟨r,_,inv⟩:=ShortTowerClockPopulation.affine_residue (b:=0) (t:=s)
    (show 0<(2:ℕ)^(elapsed xs+2) by positivity)
    ((by decide : Nat.Coprime 2 3).pow (elapsed xs+2) (k+2))
  obtain ⟨f,inc,allLoc⟩:=TowerClockPlacement.diagonal B k r room
  refine ⟨f,inc,fun i il => ?_⟩
  have loc:=allLoc i il
  have res:=loc.dyadic.of_dvd (pow_dvd_pow (2:ℕ) (show elapsed xs+2≤k+21 by omega))
  have hit:Accept xs (3^(k+2)*f i) := (criterion _).mpr (by simpa only [Nat.zero_add] using (inv _).mpr res)
  have oddcrest:=RelayTowerWords.odd_source hit
  have odd : f i%2=1 := by
    rw [Nat.mul_mod,show 3^(k+2)%2=1 by simp [Nat.pow_mod]] at oddcrest
    simpa using oddcrest
  have big:3^(2*(elapsed xs+2))≤3^(k+2)*f i :=
    (Nat.pow_le_pow_right (by decide : 0<3) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨loc.unit,odd,loc.above,loc.below,hit,direct nonempty hit,optimal nonempty hit big,?_⟩
  intro j hj K hk
  have kp : 0<K := by simp only [Finset.mem_insert,Finset.mem_singleton] at hk;omega
  have grow : 3^(k+2)*f i≤K*(3^(k+2)*f i) := Nat.le_mul_of_pos_left _ kp
  have worst:=worst_halvings (K*(3^(k+2)*f i)-1) j
  have keep:2^(elapsed xs+2)*B<2^(elapsed xs+2)*T^[j] (K*(3^(k+2)*f i)-1) :=
    (floor_room loc time).trans_le ((Nat.sub_le_sub_right grow 1).trans
      (worst.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj))))
  exact Nat.lt_of_mul_lt_mul_left keep

#print axioms direct
#print axioms optimal
#print axioms many
end CollatzConjecture.IteratedTowerMeetings
