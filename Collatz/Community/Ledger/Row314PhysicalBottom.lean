import Collatz.Community.Ledger.Row314PhysicalSteps
import Collatz.Community.Ledger.Row314PhysicalLower
import Collatz.Community.Ledger.Row314PhysicalUpper
import Collatz.Community.Ledger.Row314PhysicalSeven

namespace CollatzConjecture.Row314PhysicalBottom
open Row314PhysicalChain (Pass Inv)
open Row314PhysicalSteps (Stock pass523 pass91 pass235)
open Row314PhysicalLower (pass3250 pass34952626 pass5140)
open Row314PhysicalUpper (pass7282)
open Row314PhysicalSeven (pass811)
open ThreeRow224Price (Live)
open TriplingNineStackedThree (Bottom)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 52000000
set_option maxRecDepth 80000

variable {P : ℕ → Prop} {H b : ℕ}

theorem comp (inv : Inv P) (c : ℕ) (row : c%4608=3250) : Pass P 116 c := by
  obtain ⟨t,rfl⟩ : ∃ t, c=3250+4608*t := ⟨c/4608,by omega⟩
  exact pass3250 inv t

theorem close {d : ℕ} (inv : Inv P) (s : Stock P H)
    (offer : Pass P d b) (le : d ≤ 128) (room : 2^128*b < H) : Q P b :=
  Row314PhysicalSteps.close inv s (comp inv) offer
    ((Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) le)).trans_lt room)

theorem first (inv : Inv P) (s : Stock P H) (row : b%288=244)
    (room : 2^128*b < H) : Q P b := by
  by_cases top : b%9216=5140
  · obtain ⟨t,rfl⟩ : ∃ t, b=5140+9216*t := ⟨b/9216,by omega⟩
    exact close inv s (pass5140 inv t) le_rfl room
  have yes : Live b := ⟨Or.inl ⟨b/288,by omega,by omega⟩,Or.inl row⟩
  exact s b yes (by omega)

theorem middle (inv : Inv P) (s : Stock P H) (row : b%144=91)
    (room : 2^128*b < H) : Q P b := by
  by_cases a : b%288=91
  · exact close inv s (pass91 inv a) (by decide) room
  by_cases e : b%576=523
  · exact close inv s (pass523 inv e) (by decide) room
  by_cases f : b%1152=235
  · exact close inv s (pass235 inv f) (by decide) room
  obtain ⟨t,rfl⟩ : ∃ t, b=811+1152*t := ⟨b/1152,by omega⟩
  exact close inv s (pass811 inv t) (by decide) room

theorem seed {g v : ℕ} (row : b%288=82) (eq : 3*b=278+4^(g+11)*v) :
    b%37748736=34952626 := by
  have d : 4^11 ∣ 4^(g+11)*v := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega)) _
  obtain ⟨q,hq⟩ := d
  have e : 3*b=278+4194304*q := eq.trans (by rw [hq,show (4:ℕ)^11=4194304 by decide +kernel])
  let u := 2*(b/288)-9709*q-1
  have r : q=25+27*u := by unfold u; omega
  have eb : b=34952626+37748736*u := by omega
  rw [eb,Nat.add_mul_mod_self_left]

theorem last (inv : Inv P) (s : Stock P H) (row : b%288=82)
    (room : 2^128*b < H) : Q P b := by
  by_cases a : b%9216=7282
  · obtain ⟨t,rfl⟩ : ∃ t, b=7282+9216*t := ⟨b/9216,by omega⟩
    exact close inv s (pass7282 inv t) (by decide) room
  by_cases e : b%4608=3250
  · exact close inv s (comp inv b e) (by decide) room
  by_cases f : b%37748736=34952626
  · obtain ⟨t,rfl⟩ : ∃ t, b=34952626+37748736*t := ⟨b/37748736,by omega⟩
    exact close inv s (pass34952626 inv t) (by decide) room
  apply s b _ (by omega)
  refine ⟨Or.inr (Or.inr ⟨b/288,by omega,?_⟩),Or.inr row⟩
  rintro (u|v|⟨g,v,eq,_⟩)
  · omega
  · omega
  exact f (seed row eq)

theorem bottom (inv : Inv P) (s : Stock P H) (row : Bottom b)
    (room : 2^128*b < H) : Q P b := by
  rcases row with r|r|r
  · exact first inv s r room
  · exact middle inv s r room
  exact last inv s r room

#print axioms comp
#print axioms first
#print axioms middle
#print axioms seed
#print axioms last
#print axioms bottom
end CollatzConjecture.Row314PhysicalBottom
