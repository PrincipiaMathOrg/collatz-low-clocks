import Collatz.Community.Ledger.Row314SeedMergerDichotomy
import Mathlib.Data.Nat.Factorization.Basic

/-! # Positive-seed clock defect, guarded pair contacts and paired selection (bundle)

Three modules ported verbatim from n-e81f04340a (blocks 0, 1) and n-654f0384f8 (block 0), each in its
own namespace (`Row314PositiveSeedClockDefect`, `Row314GuardedSeedPairContacts`,
`Row314PositiveSeedPairedSelection`), bundled into one landing. Only the imports between them were removed. -/

-- ===== Row314PositiveSeedClockDefect (bundled) =====
namespace CollatzConjecture.Row314PositiveSeedClockDefect

open Function

def defect (x offset j : ℕ) : ℤ := (j:ℤ)-2*((shortcutOddCount j x+offset:ℕ):ℤ)

def shifted (x offset width scale w : ℕ) : ℕ := x+2^width*(3^offset*(scale*w))

private theorem odd_add (i j x : ℕ) :
    shortcutOddCount (i+j) x=shortcutOddCount i x+shortcutOddCount j ((shortcutStep^[i]) x) := by
  apply Nat.pow_right_injective (by decide : 1<(3:ℕ))
  change (3:ℕ)^shortcutOddCount (i+j) x=3^(shortcutOddCount i x+shortcutOddCount j ((shortcutStep^[i]) x))
  rw [← shortcutSlope_eq_three_pow,shortcutSlope_add,pow_add,
      shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]

private theorem cycle_laps (d : ℕ) :
    (shortcutStep^[2*d]) 1=1 ∧ shortcutOddCount (2*d) 1=d := by
  induction d with
  | zero => exact ⟨rfl, by decide +kernel⟩
  | succ d ih =>
    rw [show 2*(d+1)=2+2*d by omega,iterate_add_apply,ih.1]
    rw [show 2+2*d=2*d+2 by omega,odd_add,ih.1,ih.2]
    refine ⟨by decide +kernel, ?_⟩
    rw [show shortcutOddCount 2 1=1 by decide +kernel]

theorem defect_independent_of_one_clock {x e i j : ℕ} (hi : (shortcutStep^[i]) x=1)
    (hj : (shortcutStep^[j]) x=1) : defect x e i=defect x e j := by
  wlog h : i≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have atOne : (shortcutStep^[d]) 1=1 := by
    rw [Nat.add_comm i d,iterate_add_apply,hi] at hj
    exact hj
  have even : d=2*(d/2) := by
    by_contra no
    have odd : d=2*(d/2)+1 := by omega
    have contrad : (shortcutStep^[2*(d/2)+1]) 1=1 := by rwa [← odd]
    rw [iterate_succ_apply',(cycle_laps (d/2)).1] at contrad
    exact (by decide +kernel : shortcutStep 1≠1) contrad
  have count : shortcutOddCount d 1=d/2 := by
    conv_lhs => rw [even]
    exact (cycle_laps (d/2)).2
  unfold defect
  rw [odd_add,hi,count]
  push_cast
  omega

private theorem pow_two_three_unique {p q u v : ℕ} (eq : 2^p*3^u=2^q*3^v) : p=q ∧ u=v := by
  have two := congrArg (fun x : ℕ => x.factorization 2) eq
  have three := congrArg (fun x : ℕ => x.factorization 3) eq
  have prime2 : Nat.Prime 2 := by decide
  have prime3 : Nat.Prime 3 := by decide
  have value (p u : ℕ) : (2^p*3^u).factorization = Finsupp.single 2 p+Finsupp.single 3 u := by
    rw [Nat.factorization_mul (by positivity) (by positivity),prime2.factorization_pow,prime3.factorization_pow]
  rw [value,value] at two three
  constructor
  · simpa using two
  · simpa using three

private theorem translated {x offset width scale i : ℕ} (fit : i≤ width) (w : ℕ) :
    (shortcutStep^[i]) (shifted x offset width scale w) =
      (shortcutStep^[i]) x+shortcutSlope i x*(2^(width-i)*(3^offset*(scale*w))) := by
  have pow : (2:ℕ)^width=2^i*2^(width-i) := by rw [← pow_add,Nat.add_sub_of_le fit]
  have form : shifted x offset width scale w=x+2^i*(2^(width-i)*(3^offset*(scale*w))) := by
    unfold shifted
    rw [pow,Nat.mul_assoc]
  rw [form,shortcutIterate_add_pow]

/-- One affine contact into the positive cycle fixes the difference of
the binary widths from the two phase-one clock defects. -/
theorem defect_of_affine_contact {x y e f P Q i j scale : ℕ}
    (scalePos : 0<scale) (fitX : i≤ P) (fitY : j≤ Q)
    (xOne : (shortcutStep^[i]) x=1) (yOne : (shortcutStep^[j]) y=1)
    (contact : ∀ w, (shortcutStep^[i]) (shifted x e P scale w)=
      (shortcutStep^[j]) (shifted y f Q scale w)) :
    (P:ℤ)-Q=defect x e i-defect y f j := by
  have same := contact 1
  rw [translated fitX,translated fitY,xOne,yOne] at same
  have factor : (2:ℕ)^(P-i)*3^(shortcutOddCount i x+e) = 2^(Q-j)*3^(shortcutOddCount j y+f) := by
    apply Nat.eq_of_mul_eq_mul_right scalePos
    have mid := Nat.add_left_cancel same
    simp only [shortcutSlope_eq_three_pow,Nat.mul_one] at mid
    calc
      _ = 3^shortcutOddCount i x*(2^(P-i)*(3^e*scale)) := by rw [pow_add]; ring
      _ = 3^shortcutOddCount j y*(2^(Q-j)*(3^f*scale)) := mid
      _ = _ := by rw [pow_add]; ring
  obtain ⟨clock,gain⟩ := pow_two_three_unique factor
  unfold defect
  push_cast
  omega

/-- Conversely, the defect equality yields matching two affine starts
at the stated clock pair if the effective odd counts agree. -/
theorem affine_contact_of_defect {x y e f P Q i j scale : ℕ} (fitX : i≤ P) (fitY : j≤ Q)
    (xOne : (shortcutStep^[i]) x=1) (yOne : (shortcutStep^[j]) y=1)
    (clock : (P:ℤ)-Q=defect x e i-defect y f j)
    (gain : shortcutOddCount i x+e=shortcutOddCount j y+f) (w : ℕ) :
    (shortcutStep^[i]) (shifted x e P scale w)=(shortcutStep^[j]) (shifted y f Q scale w) := by
  unfold defect at clock
  push_cast at clock
  have sameWidth : P-i=Q-j := by omega
  rw [translated fitX,translated fitY,xOne,yOne,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,sameWidth]
  congr 1
  calc
    _ = 2^(Q-j)*3^(shortcutOddCount i x+e)*(scale*w) := by rw [pow_add]; ring
    _ = 2^(Q-j)*3^(shortcutOddCount j y+f)*(scale*w) := by rw [gain]
    _ = _ := by rw [pow_add]; ring

/-- The two-arm total defect is independent of its separate phase-one clocks.
Summing this identity over straight or crossed contacts telescopes on a return
through positive seed centres, so the total binary width drop must vanish. -/
theorem paired_width_balance {x₀ x₁ y₀ y₁ e₀ e₁ f₀ f₁ P Q i₀ i₁ j₀ j₁ scale : ℕ}
    (scalePos : 0<scale) (hx₀ : i₀≤ P) (hx₁ : i₁≤ P) (hy₀ : j₀≤ Q) (hy₁ : j₁≤ Q)
    (ox₀ : (shortcutStep^[i₀]) x₀=1) (ox₁ : (shortcutStep^[i₁]) x₁=1)
    (oy₀ : (shortcutStep^[j₀]) y₀=1) (oy₁ : (shortcutStep^[j₁]) y₁=1)
    (meet₀ : ∀ w, (shortcutStep^[i₀]) (shifted x₀ e₀ P scale w)=
      (shortcutStep^[j₀]) (shifted y₀ f₀ Q scale w))
    (meet₁ : ∀ w, (shortcutStep^[i₁]) (shifted x₁ e₁ P scale w)=
      (shortcutStep^[j₁]) (shifted y₁ f₁ Q scale w)) :
    2*((P:ℤ)-Q) = (defect x₀ e₀ i₀+defect x₁ e₁ i₁)-(defect y₀ f₀ j₀+defect y₁ f₁ j₁) := by
  have h₀ := defect_of_affine_contact scalePos hx₀ hy₀ ox₀ oy₀ meet₀
  have h₁ := defect_of_affine_contact scalePos hx₁ hy₁ ox₁ oy₁ meet₁
  omega


/-- Two successful arms have a uniform direct merger precisely when their
normalized phase-one defects agree. -/
theorem balanced_clock_iff_equal_defects {h l r : ℕ}
    (hitL : (shortcutStep^[l]) (Row314SeedMergerDichotomy.lower h)=1)
    (hitR : (shortcutStep^[r]) (Row314SeedMergerDichotomy.upper h)=1) :
    (∃ j, Row314SeedMergerDichotomy.Balanced h j) ↔
      defect (Row314SeedMergerDichotomy.lower h) 0 l =
        defect (Row314SeedMergerDichotomy.upper h) 2 r := by
  let a := Row314SeedMergerDichotomy.lower h
  let b := Row314SeedMergerDichotomy.upper h
  change (shortcutStep^[l]) a=1 at hitL
  change (shortcutStep^[r]) b=1 at hitR
  constructor
  · rintro ⟨k,meet,gain⟩
    let s := l+r+k
    have fit : k≤ s := by dsimp [s]; omega
    obtain ⟨d,atS⟩ := Nat.exists_eq_add_of_le fit
    have congruent : (shortcutStep^[s]) a=(shortcutStep^[s]) b :=
      Row314SeedMergerDichotomy.direct_later fit meet
    have count : shortcutOddCount s a=shortcutOddCount s b+2 := by
      have morph : shortcutSlope s a=9*shortcutSlope s b := by
        rw [atS,shortcutSlope_add,shortcutSlope_add,
          show (shortcutStep^[k]) a=(shortcutStep^[k]) b from meet,
          show shortcutSlope k a=9*shortcutSlope k b from gain,Nat.mul_assoc]
      rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at morph
      apply Nat.pow_right_injective (by decide : 1<(3:ℕ))
      change (3:ℕ)^shortcutOddCount s a=3^(shortcutOddCount s b+2)
      rw [pow_add,Nat.mul_comm (3^shortcutOddCount s b) (3^2)]
      exact morph
    have oneCycle (e : ℕ) : Row314SeedMergerDichotomy.InCycle ((shortcutStep^[e]) 1) := by
      induction e with
      | zero => exact .inl rfl
      | succ e ih =>
        rw [iterate_succ_apply']
        rcases ih with one | two
        · rw [one]; exact .inr (by decide)
        · rw [two]; exact .inl (by decide)
    have cyc : Row314SeedMergerDichotomy.InCycle ((shortcutStep^[s]) a) := by
      have later : l≤ s := by dsimp [s]; omega
      obtain ⟨e,split⟩ := Nat.exists_eq_add_of_le later
      rw [split,Nat.add_comm l e,iterate_add_apply,hitL]
      exact oneCycle e
    rcases cyc with at1 | at2
    · rw [defect_independent_of_one_clock hitL at1,
        defect_independent_of_one_clock hitR (congruent.symm.trans at1)]
      unfold defect
      push_cast
      omega
    · have nextL : (shortcutStep^[s+1]) a=1 := by rw [iterate_succ_apply',at2]; decide
      have nextR : (shortcutStep^[s+1]) b=1 := by rw [iterate_succ_apply',← congruent,at2]; decide
      rw [defect_independent_of_one_clock hitL nextL,defect_independent_of_one_clock hitR nextR]
      have oddL : shortcutOddCount (s+1) a=shortcutOddCount s a := by
        rw [odd_add,at2,show shortcutOddCount 1 2=0 by decide,Nat.add_zero]
      have oddR : shortcutOddCount (s+1) b=shortcutOddCount s b := by
        rw [odd_add,←congruent,at2,show shortcutOddCount 1 2=0 by decide,Nat.add_zero]
      unfold defect
      rw [oddL,oddR]
      push_cast
      omega
  · intro equal
    let c := max (shortcutOddCount l a) (shortcutOddCount r b+2)
    let dL := c-shortcutOddCount l a
    let dR := c-(shortcutOddCount r b+2)
    have lc : shortcutOddCount l a+dL=c := by dsimp [dL,c]; omega
    have rc : shortcutOddCount r b+2+dR=c := by dsimp [dR,c]; omega
    have together : l+2*dL=r+2*dR := by
      change defect a 0 l=defect b 2 r at equal
      unfold defect at equal
      push_cast at equal
      omega
    refine ⟨l+2*dL,⟨?_,?_⟩⟩
    · change (shortcutStep^[l+2*dL]) a=(shortcutStep^[l+2*dL]) b
      have left : (shortcutStep^[l+2*dL]) a=1 := by
        rw [Nat.add_comm l _,iterate_add_apply,hitL,(cycle_laps dL).1]
      have right : (shortcutStep^[r+2*dR]) b=1 := by
        rw [Nat.add_comm r _,iterate_add_apply,hitR,(cycle_laps dR).1]
      rw [left,together,right]
    · change shortcutSlope (l+2*dL) a=9*shortcutSlope (l+2*dL) b
      nth_rw 2 [together]
      rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,odd_add,odd_add,hitL,hitR,
        (cycle_laps dL).2,(cycle_laps dR).2,lc]
      have expo : c=shortcutOddCount r b+dR+2 := by omega
      rw [expo,pow_add]
      ring

#print axioms defect_independent_of_one_clock
#print axioms defect_of_affine_contact
#print axioms affine_contact_of_defect
#print axioms paired_width_balance
#print axioms balanced_clock_iff_equal_defects
end CollatzConjecture.Row314PositiveSeedClockDefect

-- ===== Row314GuardedSeedPairContacts (bundled) =====
namespace CollatzConjecture.Row314GuardedSeedPairContacts

open Function
open Row314PositiveSeedClockDefect (shifted affine_contact_of_defect)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def B (t : ℕ) : ℕ := 82+9*2^29*t

def U (t : ℕ) : ℕ := 737+81*2^29*t

private theorem guarded_forms (a p w : ℕ) (h : 29≤p) :
    B (a+2^(p-29)*w)=shifted (B a) 0 p 9 w ∧
    U (a+2^(p-29)*w)=shifted (U a) 2 p 9 w := by
  have factor : (2:ℕ)^29*2^(p-29)=2^p := by rw [← pow_add,Nat.add_sub_of_le h]
  constructor
  · unfold B shifted
    calc
      _ = 82+9*2^29*a+9*(2^29*2^(p-29))*w := by ring
      _ = _ := by rw [factor,pow_zero]; ring
  · unfold U shifted
    calc
      _ = 737+81*2^29*a+81*(2^29*2^(p-29))*w := by ring
      _ = _ := by rw [factor]; ring

/-- Unequal clocks share the actual two physical arms. The buyer and helper
slopes differ by a binary factor 2^72, with no additional ternary restriction. -/
theorem straight_pair (w : ℕ) :
    (shortcutStep^[472]) (B (2210+2^508*w))=(shortcutStep^[400]) (B (2016+2^436*w)) ∧
    (shortcutStep^[537]) (U (2210+2^508*w))=(shortcutStep^[465]) (U (2016+2^436*w)) := by
  obtain ⟨lBuyer,uBuyer⟩ := guarded_forms 2210 537 w (by decide)
  obtain ⟨lHelper,uHelper⟩ := guarded_forms 2016 465 w (by decide)
  constructor
  · rw [lBuyer,lHelper]
    exact affine_contact_of_defect (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) w
  · rw [uBuyer,uHelper]
    exact affine_contact_of_defect (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) w

/-- The crossed version reduces the binary width by 66. -/
theorem crossed_pair (w : ℕ) :
    (shortcutStep^[531]) (B (685+2^502*w))=(shortcutStep^[465]) (U (2016+2^436*w)) ∧
    (shortcutStep^[466]) (U (685+2^502*w))=(shortcutStep^[400]) (B (2016+2^436*w)) := by
  obtain ⟨lBuyer,uBuyer⟩ := guarded_forms 685 531 w (by decide)
  obtain ⟨lHelper,uHelper⟩ := guarded_forms 2016 465 w (by decide)
  constructor
  · rw [lBuyer,uHelper]
    exact affine_contact_of_defect (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) w
  · rw [uBuyer,lHelper]
    exact affine_contact_of_defect (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) w

private theorem no_straight_buyer_direct {w k : ℕ} (positive : 0<w) (fit : k≤537) :
    (shortcutStep^[k]) (B (2210+2^508*w))≠(shortcutStep^[k]) (U (2210+2^508*w)) := by
  open Row314SeedMergerDichotomy in
  have no : ¬Direct (2^24*2210+2^532*w) k :=
    no_direct_through_width (j:=191) (by decide)
      (.inr (by decide +kernel)) (.inl (by decide +kernel))
      (fun h => (by unfold Direct; decide +kernel : ¬Direct (2^24*2210) 191) h.1) positive fit
  have addr : 2^24*2210+2^532*w=2^24*(2210+2^508*w) := by
    rw [show (2:ℕ)^532=2^24*2^508 by rw [← pow_add]]
    ring
  rw [addr] at no
  unfold Row314SeedMergerDichotomy.Direct at no
  have bottom (t : ℕ) : Row314SeedMergerDichotomy.lower (2^24*t)=B t := by
    unfold B Row314SeedMergerDichotomy.lower
    ring
  have top (t : ℕ) : Row314SeedMergerDichotomy.upper (2^24*t)=U t := by
    unfold U Row314SeedMergerDichotomy.upper
    rw [bottom]
    unfold B
    omega
  simpa only [bottom,top] using no

/-- The straight pair is a transfer to a different helper even though neither
buyer arm meets the other at any clock in the certified window. -/
theorem straight_is_not_direct {w k : ℕ} (positive : 0<w) (fit : k≤537) :
    (shortcutStep^[k]) (B (2210+2^508*w))≠(shortcutStep^[k]) (U (2210+2^508*w)) :=
  no_straight_buyer_direct positive fit

/-- Arithmetic sufficient condition for the strict old-price comparison.
The fee premises are explicit. This theorem does not assign either tariff. -/
theorem straight_price_if_fees {W : ℕ → ℕ} {w A C : ℕ} (positive : 0<w) (wallet : 0<A)
    (bucket : C≤2^71*A)
    (helper : W (B (2016+2^436*w))≤C*B (2016+2^436*w))
    (buyer : A*B (2210+2^508*w)≤W (B (2210+2^508*w))) :
    W (B (2016+2^436*w))<W (B (2210+2^508*w)) := by
  have addr : 2^71*B (2016+2^436*w)<B (2210+2^508*w) := by
    let F : ℕ := 9*2^29*2^507
    have extra : 2^71*(82+9*2^29*2016)<F := by decide +kernel
    have mul : F≤F*w := Nat.le_mul_of_pos_right _ positive
    have left : 2^71*B (2016+2^436*w)=2^71*(82+9*2^29*2016)+F*w := by
      unfold B F
      rw [show (2:ℕ)^507=2^71*2^436 by rw [← pow_add]]
      ring
    have right : B (2210+2^508*w)=82+9*2^29*2210+2*(F*w) := by
      unfold B F
      rw [show (2:ℕ)^508=2^507*2 by rw [← pow_succ]]
      ring
    rw [left,right]
    omega
  calc
    _ ≤ C*B (2016+2^436*w) := helper
    _ ≤ (2^71*A)*B (2016+2^436*w) := Nat.mul_le_mul_right _ bucket
    _ = A*(2^71*B (2016+2^436*w)) := by ring
    _ < A*B (2210+2^508*w) := Nat.mul_lt_mul_of_pos_left addr wallet
    _ ≤ _ := buyer

#print axioms straight_pair
#print axioms crossed_pair
#print axioms straight_is_not_direct
#print axioms straight_price_if_fees
end CollatzConjecture.Row314GuardedSeedPairContacts

-- ===== Row314PositiveSeedPairedSelection (bundled) =====
namespace CollatzConjecture.Row314PositiveSeedPairedSelection

open Function
open Row314PositiveSeedClockDefect (defect shifted affine_contact_of_defect defect_independent_of_one_clock)

private theorem one_laps (k : ℕ) :
    (shortcutStep^[2*k]) 1=1 ∧ shortcutSlope (2*k) 1=3^k := by
  induction k with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,iterate_add_apply,ih.1,
      show 2+2*k=2*k+2 by omega,shortcutSlope_add,ih.1,ih.2]
    constructor
    · decide +kernel
    · rw [show shortcutSlope 2 1=3 by decide +kernel,pow_succ]

private theorem extend_one {x i : ℕ} (one : (shortcutStep^[i]) x=1) (laps : ℕ) :
    (shortcutStep^[i+2*laps]) x=1 ∧
      shortcutOddCount (i+2*laps) x=shortcutOddCount i x+laps := by
  constructor
  · rw [Nat.add_comm i _,iterate_add_apply,one,(one_laps laps).1]
  · apply Nat.pow_right_injective (by decide : 1<(3:ℕ))
    change (3:ℕ)^shortcutOddCount (i+2*laps) x=3^(shortcutOddCount i x+laps)
    rw [← shortcutSlope_eq_three_pow,shortcutSlope_add,one,(one_laps laps).2,pow_add,
      shortcutSlope_eq_three_pow]

private theorem align_arms {x y i j e f : ℕ} (xOne : (shortcutStep^[i]) x=1)
    (yOne : (shortcutStep^[j]) y=1) :
    ∃ u v, (shortcutStep^[u]) x=1 ∧ (shortcutStep^[v]) y=1 ∧
      shortcutOddCount u x+e=shortcutOddCount v y+f ∧
      (u:ℤ)-v=defect x e i-defect y f j := by
  let A := max (shortcutOddCount i x+e) (shortcutOddCount j y+f)
  let p := A-(shortcutOddCount i x+e)
  let q := A-(shortcutOddCount j y+f)
  obtain ⟨atX,countX⟩ := extend_one xOne p
  obtain ⟨atY,countY⟩ := extend_one yOne q
  have hx : shortcutOddCount i x+e+p=A := by dsimp [p,A]; omega
  have hy : shortcutOddCount j y+f+q=A := by dsimp [q,A]; omega
  refine ⟨i+2*p,j+2*q,atX,atY,?_,?_⟩
  · rw [countX,countY]
    omega
  · rw [defect_independent_of_one_clock xOne atX,defect_independent_of_one_clock yOne atY]
    unfold defect
    rw [countX,countY]
    push_cast
    omega

/-- Equal defect differences suffice for two whole affine contacts. The
output widths may exceed any required base precision. The target arms can
be given in either order to obtain straight or crossed contacts. -/
theorem paired_selection {x₀ x₁ y₀ y₁ i₀ i₁ j₀ j₁ e₀ e₁ f₀ f₁ scale d : ℕ}
    (ox₀ : (shortcutStep^[i₀]) x₀=1) (ox₁ : (shortcutStep^[i₁]) x₁=1)
    (oy₀ : (shortcutStep^[j₀]) y₀=1) (oy₁ : (shortcutStep^[j₁]) y₁=1)
    (difference₀ : (d:ℤ)=defect x₀ e₀ i₀-defect y₀ f₀ j₀)
    (difference₁ : (d:ℤ)=defect x₁ e₁ i₁-defect y₁ f₁ j₁) (precision : ℕ) :
    ∃ P Q u₀ u₁ v₀ v₁, precision≤ Q ∧ P=Q+d ∧
      ∀ w, (shortcutStep^[u₀]) (shifted x₀ e₀ P scale w)=
        (shortcutStep^[v₀]) (shifted y₀ f₀ Q scale w) ∧
        (shortcutStep^[u₁]) (shifted x₁ e₁ P scale w)=
        (shortcutStep^[v₁]) (shifted y₁ f₁ Q scale w) := by
  obtain ⟨u₀,v₀,xOne₀,yOne₀,gain₀,clock₀⟩ := align_arms (e:=e₀) (f:=f₀) ox₀ oy₀
  obtain ⟨u₁,v₁,xOne₁,yOne₁,gain₁,clock₁⟩ := align_arms (e:=e₁) (f:=f₁) ox₁ oy₁
  let Q := precision+v₀+v₁
  have diff₀ : (u₀:ℤ)-v₀=d := clock₀.trans difference₀.symm
  have diff₁ : (u₁:ℤ)-v₁=d := clock₁.trans difference₁.symm
  have uFit₀ : u₀≤ Q+d := by dsimp [Q]; omega
  have uFit₁ : u₁≤ Q+d := by dsimp [Q]; omega
  have vFit₀ : v₀≤ Q := by dsimp [Q]; omega
  have vFit₁ : v₁≤ Q := by dsimp [Q]; omega
  refine ⟨Q+d,Q,u₀,u₁,v₀,v₁,by dsimp [Q]; omega,rfl,?_⟩
  intro w
  exact ⟨affine_contact_of_defect uFit₀ vFit₀ xOne₀ yOne₀
    (by rw [defect_independent_of_one_clock xOne₀ ox₀,defect_independent_of_one_clock yOne₀ oy₀,←difference₀]; push_cast; omega)
    gain₀ w,
    affine_contact_of_defect uFit₁ vFit₁ xOne₁ yOne₁
    (by rw [defect_independent_of_one_clock xOne₁ ox₁,defect_independent_of_one_clock yOne₁ oy₁,←difference₁]; push_cast; omega)
    gain₁ w⟩

/-- The effective total defect is an exact potential for positive-seed
clock alignments. It precludes a net width drop along any closed chain. -/
theorem total_drop_telescopes (total loss : ℕ → ℤ) (n : ℕ)
    (each : ∀ i<n, 2*loss i=total i-total (i+1)) :
    2*(∑ i ∈ Finset.range n, loss i)=total 0-total n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih (fun i hi => each i (by omega))
    have last : 2*loss n=total n-total (n+1) := each n (by omega)
    rw [Finset.sum_range_succ,mul_add,before,last]
    ring

/-- If intermediate physical strides include ternary factors, their exact
exchange rate is two units of binary width per ternary exponent. The adjusted
width telescopes, so cancelling the ternary factors in a closed chain of
positive phase-one contacts cannot leave a nonzero binary width change. -/
theorem adjusted_width_balance {x₀ x₁ y₀ y₁ e₀ e₁ f₀ f₁ P Q R S i₀ i₁ j₀ j₁ : ℕ}
    (balance : 2*((P:ℤ)-Q) =
      (defect x₀ (e₀+R) i₀+defect x₁ (e₁+R) i₁)-
      (defect y₀ (f₀+S) j₀+defect y₁ (f₁+S) j₁)) :
    2*(((P:ℤ)+2*R)-((Q:ℤ)+2*S)) =
      (defect x₀ e₀ i₀+defect x₁ e₁ i₁)-(defect y₀ f₀ j₀+defect y₁ f₁ j₁) := by
  unfold defect at *
  push_cast at *
  omega

#print axioms paired_selection
#print axioms total_drop_telescopes
#print axioms adjusted_width_balance
end CollatzConjecture.Row314PositiveSeedPairedSelection
