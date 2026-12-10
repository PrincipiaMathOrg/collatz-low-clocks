import Collatz.Community.Ledger.TriplingIntervalGermFrame
import Collatz.Community.Ledger.TriplingIntervalGermTables
import Collatz.Community.Ledger.TriplingClockThreeSixEight

/-! # Charged residues and sharpness of the first-gate table

The finite table forces any permitted first purchase at the clock-two
interval germ to use a helper in the residue 10 modulo 16. The four
remaining slopes are realized on a common cylinder at the original 38n
wallet. These witnesses certify the ordinary prefix and first purchase;
the continuation needed for interval descent is a separate condition. -/

namespace CollatzConjecture.TriplingIntervalGermTree
open TriplingMixedFork Affine AstraZeroTable TriplingChargedClassRank
open TriplingIntervalChargedExcept (avoids)

/-- These are exactly the four exceptional slopes over the ternary shadow 10. -/
def ClockTwoSlopes (γ : ℚ) : Prop :=
  γ=32 ∨ γ=128/9 ∨ γ=131072/6561 ∨ γ=2097152/59049

/-- All 26 first gates meet a permanent charged class or the clock-two
profile 10 mod 16. The last alternative retains the exact surviving slopes. -/
theorem classified_marks {A C K i j l z : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z)
    (hc : Classified ((eval (frame i j l z) (C,K)).ter-1)
                     ((eval (frame i j l z) (C,K)).slope)) :
    avoids (C,K) 4782969 1=false ∨
    avoids (C,K) 1099511627776 1099511627768=false ∨
    avoids (C,K) 16 3=false ∨
    (avoids (C,K) 16 10=false ∧ (eval (frame i j l z) (C,K)).ter-1=10 ∧
      ClockTwoSlopes ((eval (frame i j l z) (C,K)).slope)) := by
  rcases hc with h|⟨t,s⟩|⟨t,s⟩|⟨t,s⟩|⟨t,s⟩|⟨t,s⟩|⟨t,s⟩|⟨t,s⟩
  · left
    exact ternary_mark (u:=14) (r:=1) h
  · right; left
    apply binary_mark (u:=40) (d:=1) (p:=-8) ht hb (by decide) (by decide)
    rw [t,s]; norm_num
  · right; left
    apply binary_mark (u:=40) (d:=1) (p:=-8) ht hb (by decide) (by decide)
    rw [t,s]; norm_num
  · right; right; left
    apply binary_mark (u:=4) (d:=27) (p:=-511) ht hb (by decide) (by decide)
    rw [t,s]; norm_num
  · refine Or.inr (Or.inr (Or.inr ⟨?_,t,Or.inl s⟩))
    apply binary_mark (u:=4) (d:=1) (p:=-22) ht hb (by decide) (by decide)
    rw [t,s]; norm_num
  · refine Or.inr (Or.inr (Or.inr ⟨?_,t,Or.inr (Or.inl s)⟩))
    apply binary_mark (u:=4) (d:=9) (p:=-38) ht hb (by decide) (by decide)
    rw [t,s]; norm_num
  · refine Or.inr (Or.inr (Or.inr ⟨?_,t,Or.inr (Or.inr (Or.inl s))⟩))
    apply binary_mark (u:=4) (d:=6561) (p:=-65462) ht hb (by decide) (by decide)
    rw [t,s]; norm_num
  · refine Or.inr (Or.inr (Or.inr ⟨?_,t,Or.inr (Or.inr (Or.inr s))⟩))
    apply binary_mark (u:=4) (d:=59049) (p:=-1506662) ht hb (by decide) (by decide)
    rw [t,s]; norm_num

private theorem exclude {bl : List (ℕ×ℕ)} {C K m r : ℕ} (perm : permit bl (C,K)=true)
    (mem : (m,r) ∈ bl) (hit : avoids (C,K) m r=false) : False := by
  have h := List.all_eq_true.mp perm (m,r) mem
  exact Bool.noConfusion (h.symm.trans hit)

/-- At the landed rank every affordable, permitted first gate on this
germ has the clock-two profile and one of four explicit slopes. -/
theorem base_permit_forces_clock_two {A C K i j l z : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z)
    (hc : Classified ((eval (frame i j l z) (C,K)).ter-1)
                     ((eval (frame i j l z) (C,K)).slope))
    (ok : permit TriplingClockThreeSixEight.banned (C,K)=true) :
    avoids (C,K) 16 10=false ∧ (eval (frame i j l z) (C,K)).ter-1=10 ∧
      ClockTwoSlopes ((eval (frame i j l z) (C,K)).slope) := by
  rcases classified_marks ht hb hc with hit|hit|hit|rest
  · exact (exclude ok (by decide) hit).elim
  · exact (exclude ok (by decide) hit).elim
  · exact (exclude ok (by decide) hit).elim
  · exact rest

theorem classified_excludes_permit_of_mem {bl : List (ℕ×ℕ)} {A C K i j l z : ℕ}
    (ht : A=3^j*l) (hb : 1+A=2^i*z)
    (hc : Classified ((eval (frame i j l z) (C,K)).ter-1)
                     ((eval (frame i j l z) (C,K)).slope))
    (m1 : (4782969,1)∈bl) (m2 : (1099511627776,1099511627768)∈bl)
    (m3 : (16,3)∈bl) (m4 : (16,10)∈bl) : permit bl (C,K)=false := by
  cases h : permit bl (C,K) with
  | false => rfl
  | true =>
    exfalso
    rcases classified_marks ht hb hc with hit|hit|hit|⟨hit,_⟩
    · exact exclude h m1 hit
    · exact exclude h m2 hit
    · exact exclude h m3 hit
    · exact exclude h m4 hit

theorem classified_excludes_permit {A C K i j l z : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z)
    (hc : Classified ((eval (frame i j l z) (C,K)).ter-1)
                     ((eval (frame i j l z) (C,K)).slope)) :
    permit ((16,10)::TriplingClockThreeTree.banned) (C,K)=false :=
  classified_excludes_permit_of_mem ht hb hc (by decide) (by decide) (by decide) (by decide)

theorem classified_excludes_six_eight {A C K i j l z : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z)
    (hc : Classified ((eval (frame i j l z) (C,K)).ter-1)
                     ((eval (frame i j l z) (C,K)).slope)) :
    permit ((16,10)::TriplingClockThreeSixEight.banned) (C,K)=false :=
  classified_excludes_permit_of_mem ht hb hc (by decide) (by decide) (by decide) (by decide)

open private stepForm from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- On the selected cylinder n=33480783+38263752*k, an ordinary word
reaches a gate paid by the landed checker with the specified helper slope. -/
def RealizedGate (bl : List (ℕ×ℕ)) (γ : ℚ) : Prop :=
  ∃ (w : List ℕ) (g : ℕ) (x c out : Affine.Form),
    walk (33480783,38263752) w=some x ∧
    ((g=4 ∧ c=x) ∨ (g=5 ∧ c=((x.1+1)/9,x.2/9))) ∧
    stepForm (pay bl (38*33480783) (38*38263752)) x g=some out ∧
    (eval (frame 3 14 7 4185098) c).slope=γ ∧ (eval (frame 3 14 7 4185098) c).ter-1=10

private theorem realized_at_rank {γ : ℚ}
    (h : ClockTwoSlopes γ) (bl : List (ℕ×ℕ))
    (ok : bl=TriplingClockThreeSixEight.banned ∨ bl=TriplingClockThreeTree.banned) :
    RealizedGate bl γ := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨[2, 0, 0, 0, 0, 3, 0], 4, (1071385066,1224440064), (1071385066,1224440064), (9642465593,11019960576), by rcases ok with rfl|rfl <;> decide +kernel⟩
  · exact ⟨[2, 2, 2, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3], 5, (4285540313,4897760256), (476171146,544195584), (476171146,544195584), by rcases ok with rfl|rfl <;> decide +kernel⟩
  · exact ⟨[2, 2, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 3, 3, 0, 0, 0, 3, 3, 0, 3], 5, (6019743833,6879707136), (668860426,764411904), (668860426,764411904), by rcases ok with rfl|rfl <;> decide +kernel⟩
  · exact ⟨[2, 0, 0, 0, 0, 3, 0, 0, 3, 0, 3, 3, 0, 0, 3, 3, 0, 0, 0, 3, 3, 0, 3], 5, (10701766745,12230590464), (1189085194,1358954496), (1189085194,1358954496), by rcases ok with rfl|rfl <;> decide +kernel⟩


/-- Every surviving first purchase occurs at the landed rank on the same
cylinder. Its slope-32 word ends in a forward gate; the other three end in
reverse gates. The prefix lists in the proof use the checker encoding
0=double, 1=halve, 2=odd step, 3=inverse odd step. -/
theorem all_four_realized {γ : ℚ} (h : ClockTwoSlopes γ) :
    RealizedGate TriplingClockThreeSixEight.banned γ :=
  realized_at_rank h _ (Or.inl rfl)

/-- The same four ordinary prefixes are paid at the original 26-class rank. -/
theorem all_four_realized_original {γ : ℚ} (h : ClockTwoSlopes γ) :
    RealizedGate TriplingClockThreeTree.banned γ :=
  realized_at_rank h _ (Or.inr rfl)

theorem survivor_cylinder : (33480783:ℕ)=3^14*7 ∧
    1+33480783=2^3*4185098 ∧ (38263752:ℕ)=2^3*3^14 := by decide

#print axioms all_four_realized

#print axioms classified_excludes_six_eight
#print axioms base_permit_forces_clock_two
end CollatzConjecture.TriplingIntervalGermTree

/-! # Necessity of a clock-two gate for the fixed 38n interval certificate

The public fork-free checker cannot admit a certificate when every helper
of class 10 modulo 16 is excluded. The unmodified landed rank must use
one of four specified slopes at its first paid gate on the selected leaf. -/

namespace CollatzConjecture.TriplingIntervalGermTree
open TriplingMixedFork Affine MixedPositiveShadow TriplingLowClockTree TriplingChargedClassRank

theorem reverse_helper (c : Frame) {a s : ℕ} (hm : a%81=8) (hs : s%81=0) :
    let y := eval c (a,s)
    let v := eval c ((a+1)/9,s/9)
    v.ter-1=y.ter/9 ∧ v.slope=y.slope/9 := by
  have E : 9*((a+1)/9)=a+1 := by omega
  have L : 9*(s/9)=s := by omega
  have eq : 9*(((a+1)/9:ℕ):ℚ)=(a:ℚ)+1 := by exact_mod_cast E
  have sl : 9*((s/9:ℕ):ℚ)=(s:ℚ) := by exact_mod_cast L
  dsimp [eval]
  constructor
  · linear_combination eq/9 + c.ternaryParameter*sl/9
  · linear_combination c.slopeUnit*sl/9

/-- All fork-free accepted trees reach either ordinary descent at the germ
or a physically permitted helper having one of the finite classified prices. -/
theorem classified_or_descent {bl : List (ℕ × ℕ)} (tree : NCover) (hn : NoFork tree)
    (test : gSafe bl 38 38 tree 2 1=true) :
    ∃ (i j l z A : ℕ) (c : Affine.Form), A=3^j*l ∧ 1+A=2^i*z ∧
      let f := frame i j l z
      let v := eval f c
      ((Meet f.q ⟨0,1,1⟩ v ∧ v.slope≤1 ∧ (v.slope=1 → v.ter<1)) ∨
       (permit bl c=true ∧ AstraZeroTable.Classified (v.ter-1) v.slope)) := by
  obtain ⟨i,j,A,l,z,w,⟨a,s⟩,ht,hb,hw,opp⟩ := selected_opportunity tree hn test
  let f := frame i j l z
  let y := eval f (a,s)
  have sw : Meet f.q ⟨0,1,1⟩ y := frame_meet ht hb hw
  have fq : f.q%2=1 := frame_odd ..
  have fp : 0<f.q := frame_pos ..
  cases opp with
  | descend pos left right =>
    have lim := budget (C:=a) (K:=s) (z:=z) (price:=1) ht (by simpa using left) (by simpa using right)
    exact ⟨i,j,l,z,A,(a,s),ht,hb,Or.inl ⟨sw,by simpa using lim⟩⟩
  | forward hm hs fee ba st =>
    have g : ThreeIntegral ((y.ter-2)/9) :=
      divided_integral (i:=i) (j:=j) (l:=l) (z:=z) (m:=9) (r:=1) (by decide) hm hs
    have lim := (budget (C:=a) (K:=s) (z:=z) ht ba st).1
    have info := MixedZeroAlignment.zero_gate_classified (d:=1) fq fp rfl rfl rfl sw
      (Or.inl ⟨rfl,g⟩) (by simpa using lim)
    exact ⟨i,j,l,z,A,(a,s),ht,hb,Or.inr ⟨fee,by simpa using info.2⟩⟩
  | reverse hm hs fee ba st =>
    let c : Affine.Form := ((a+1)/9,s/9)
    have g : ThreeIntegral ((y.ter-9)/81) :=
      divided_integral (i:=i) (j:=j) (l:=l) (z:=z) (m:=81) (r:=8) (by decide) hm hs
    obtain ⟨te,sl⟩ := reverse_helper f hm hs
    change (eval f c).ter-1=y.ter/9 at te
    change (eval f c).slope=y.slope/9 at sl
    have lim : (eval f c).slope≤38 := (budget (z:=z) ht ba st).1
    have info := MixedZeroAlignment.zero_gate_classified (d:=9) fq fp rfl rfl rfl sw
      (Or.inr ⟨rfl,g⟩) (by norm_num; rw [sl] at lim; linarith only [lim])
    refine ⟨i,j,l,z,A,c,ht,hb,Or.inr ⟨fee,?_⟩⟩
    rw [te,sl]
    simpa using info.2

end CollatzConjecture.TriplingIntervalGermTree

namespace CollatzConjecture.TriplingIntervalGermTree
open TriplingMixedFork Affine TriplingChargedClassRank TriplingLowClockTree

/-- At the mixed germ (−1,0) an accepted fork-free certificate must pay for
one of the classified physical first gates. -/
theorem classified_gate {bl : List (ℕ × ℕ)} (tree : NCover) (hn : NoFork tree)
    (test : gSafe bl 38 38 tree 2 1=true) :
    ∃ (i j l z A C K : ℕ), A=3^j*l ∧ 1+A=2^i*z ∧ permit bl (C,K)=true ∧
       AstraZeroTable.Classified ((eval (frame i j l z) (C,K)).ter-1)
         ((eval (frame i j l z) (C,K)).slope) := by
  obtain ⟨i,j,l,z,A,⟨C,K⟩,ht,hb,h⟩ := classified_or_descent tree hn test
  obtain ⟨meet,low,strict⟩|⟨paid,cls⟩ := h
  · have lim := ZeroShadow.ordinary_normal (frame_odd i j l z) (frame_pos i j l z)
      rfl rfl rfl (integral i j l z (C,K)) meet
    exact (not_lt_of_ge lim.1 (strict (le_antisymm low lim.2.2.1))).elim
  · exact ⟨i,j,l,z,A,C,K,ht,hb,paid,cls⟩

/-- Four classes already obstruct the entire family of fork-free interval
trees, independently of all other charged project classes. -/
theorem kill_of_mem {bl : List (ℕ×ℕ)} (tree : NCover) (hn : NoFork tree)
    (m1 : (4782969,1)∈bl) (m2 : (1099511627776,1099511627768)∈bl)
    (m3 : (16,3)∈bl) (m4 : (16,10)∈bl) : gSafe bl 38 38 tree 2 1=false := by
  cases h : gSafe bl 38 38 tree 2 1 with
  | false => rfl
  | true =>
    obtain ⟨i,j,l,z,A,C,K,ht,hb,ok,cls⟩ := classified_gate tree hn h
    have denied := classified_excludes_permit_of_mem ht hb cls m1 m2 m3 m4
    exact Bool.noConfusion (ok.symm.trans denied)

/-- Removing the clock-two profile from the public tree rank leaves no
fork-free finite certificate for the interval at wallet 38n. -/
theorem kill (tree : NCover) (hn : NoFork tree) :
    gSafe ((16,10)::TriplingClockThreeTree.banned) 38 38 tree 2 1=false :=
  kill_of_mem tree hn (by decide) (by decide) (by decide) (by decide)

/-- The same obstruction applies at the landed SixEight rank. -/
theorem kill_six_eight (tree : NCover) (hn : NoFork tree) :
    gSafe ((16,10)::TriplingClockThreeSixEight.banned) 38 38 tree 2 1=false :=
  kill_of_mem tree hn (by decide) (by decide) (by decide) (by decide)

/-- With the landed list unchanged, a successful tree needs a physical
clock-two helper from one of the four slopes surviving all other charges. -/
theorem landed_needs_clock_two (tree : NCover) (hn : NoFork tree)
    (test : gSafe TriplingClockThreeSixEight.banned 38 38 tree 2 1=true) :
    ∃ (i j l z A C K : ℕ), A=3^j*l ∧ 1+A=2^i*z ∧
      permit TriplingClockThreeSixEight.banned (C,K)=true ∧
      TriplingIntervalChargedExcept.avoids (C,K) 16 10=false ∧
      (eval (frame i j l z) (C,K)).ter-1=10 ∧
      ClockTwoSlopes (eval (frame i j l z) (C,K)).slope := by
  obtain ⟨i,j,l,z,A,C,K,ht,hb,ok,cls⟩ := classified_gate tree hn test
  exact ⟨i,j,l,z,A,C,K,ht,hb,ok,base_permit_forces_clock_two ht hb cls ok⟩

end CollatzConjecture.TriplingIntervalGermTree
