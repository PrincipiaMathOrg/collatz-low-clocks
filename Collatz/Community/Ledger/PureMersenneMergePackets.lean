import Collatz.Community.Ledger.PureIntegerRelayTail
import Collatz.Community.Ledger.PureDirectGradeResidues

namespace CollatzConjecture.PureMersenneMergePackets
open Function TriplingNineStackedThree TriplingProfile214CompensatedReceiver
open PureIntegerRelayTail (a B L)
open private select_grade from Collatz.Community.Ledger.PureDirectGradeResidues
open private affine sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem power_shape (H p r R h : ℕ) (phase : h%p=r)
    (base : (3:ℕ)^r ≡ R [MOD 2^H])
    (cycle : (3:ℕ)^p ≡ 1 [MOD 2^H]) (small : R<2^H) :
    ∃ z, (3:ℕ)^h=R+2^H*z := by
  have he : h=r+p*(h/p) := by
    have e := Nat.mod_add_div h p
    rw [phase] at e
    exact e.symm
  have hm : (3:ℕ)^h ≡ R [MOD 2^H] := by
    conv_lhs => rw [he,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using base.mul (cycle.pow (h/p))
  change (3:ℕ)^h%2^H=R%2^H at hm
  rw [Nat.mod_eq_of_lt small] at hm
  have eq := Nat.mod_add_div ((3:ℕ)^h) (2^H)
  rw [hm] at eq
  exact ⟨3^h/2^H,eq.symm⟩

private theorem tower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) : P (2^h-1) ↔ P (3^h-1) := by
  simpa only [Nat.mul_one] using odd_tower
    (TriplingProfile214LowFive.ordinary_of_hp inv) h 1 (by decide)

private theorem merge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {H h j : ℕ} (meet : shortcutStep^[H] (3^h-1)=shortcutStep^[H] (3^j-1)) :
    P (2^h-1) ↔ P (2^j-1) :=
  (tower inv h).trans ((sameLabel inv meet).trans (tower inv j).symm)

/-- The published 8-tick four packet on prepared Mersenne orbits. -/
theorem four_prepared (h : ℕ) (phase : h%64=29) :
    ∃ y, ∀ i : ℕ, (i=0 ∨ i=1 ∨ i=2 ∨ i=3) →
      shortcutStep^[8] (3^(h+i)-1)=y := by
  obtain ⟨z,hw⟩ := power_shape 8 64 29 147 h phase
    (by decide +kernel) (by decide +kernel) (by decide)
  have e0 : (3:ℕ)^(h+0)-1=146+2^8*(1*z) := by
    rw [pow_add,hw]
    omega
  have m0 : shortcutStep^[8] (3^(h+0)-1)=47+81*z := by
    rw [e0]
    exact affine 8 146 1 47 81 (by decide +kernel) (by decide +kernel) z
  have e1 : (3:ℕ)^(h+1)-1=440+2^8*(3*z) := by
    rw [pow_add,hw]
    omega
  have m1 : shortcutStep^[8] (3^(h+1)-1)=47+81*z := by
    rw [e1]
    exact affine 8 440 3 47 81 (by decide +kernel) (by decide +kernel) z
  have e2 : (3:ℕ)^(h+2)-1=1322+2^8*(9*z) := by
    rw [pow_add,hw]
    omega
  have m2 : shortcutStep^[8] (3^(h+2)-1)=47+81*z := by
    rw [e2]
    exact affine 8 1322 9 47 81 (by decide +kernel) (by decide +kernel) z
  have e3 : (3:ℕ)^(h+3)-1=3968+2^8*(27*z) := by
    rw [pow_add,hw]
    omega
  have m3 : shortcutStep^[8] (3^(h+3)-1)=47+81*z := by
    rw [e3]
    exact affine 8 3968 27 47 81 (by decide +kernel) (by decide +kernel) z
  refine ⟨47+81*z,?_⟩
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact m0
  · exact m1
  · exact m2
  · exact m3

theorem four_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (phase : h%64=29)
    (i j : ℕ) (hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3) (hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3) :
    P (2^(h+i)-1) ↔ P (2^(h+j)-1) := by
  obtain ⟨y,hy⟩ := four_prepared h phase
  exact merge inv ((hy i hi).trans (hy j hj).symm)

/-- The published 14-tick six packet on prepared Mersenne orbits. -/
theorem six_prepared (h : ℕ) (phase : h%4096=1285) :
    ∃ y, ∀ i : ℕ, (i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) →
      shortcutStep^[14] (3^(h+i)-1)=y := by
  obtain ⟨z,hw⟩ := power_shape 14 4096 1285 3315 h phase
    (by decide +kernel) (by decide +kernel) (by decide)
  have e0 : (3:ℕ)^(h+0)-1=3314+2^14*(1*z) := by
    rw [pow_add,hw]
    omega
  have m0 : shortcutStep^[14] (3^(h+0)-1)=443+2187*z := by
    rw [e0]
    exact affine 14 3314 1 443 2187 (by decide +kernel) (by decide +kernel) z
  have e1 : (3:ℕ)^(h+1)-1=9944+2^14*(3*z) := by
    rw [pow_add,hw]
    omega
  have m1 : shortcutStep^[14] (3^(h+1)-1)=443+2187*z := by
    rw [e1]
    exact affine 14 9944 3 443 2187 (by decide +kernel) (by decide +kernel) z
  have e2 : (3:ℕ)^(h+2)-1=29834+2^14*(9*z) := by
    rw [pow_add,hw]
    omega
  have m2 : shortcutStep^[14] (3^(h+2)-1)=443+2187*z := by
    rw [e2]
    exact affine 14 29834 9 443 2187 (by decide +kernel) (by decide +kernel) z
  have e3 : (3:ℕ)^(h+3)-1=89504+2^14*(27*z) := by
    rw [pow_add,hw]
    omega
  have m3 : shortcutStep^[14] (3^(h+3)-1)=443+2187*z := by
    rw [e3]
    exact affine 14 89504 27 443 2187 (by decide +kernel) (by decide +kernel) z
  have e4 : (3:ℕ)^(h+4)-1=268514+2^14*(81*z) := by
    rw [pow_add,hw]
    omega
  have m4 : shortcutStep^[14] (3^(h+4)-1)=443+2187*z := by
    rw [e4]
    exact affine 14 268514 81 443 2187 (by decide +kernel) (by decide +kernel) z
  have e5 : (3:ℕ)^(h+5)-1=805544+2^14*(243*z) := by
    rw [pow_add,hw]
    omega
  have m5 : shortcutStep^[14] (3^(h+5)-1)=443+2187*z := by
    rw [e5]
    exact affine 14 805544 243 443 2187 (by decide +kernel) (by decide +kernel) z
  refine ⟨443+2187*z,?_⟩
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5

theorem six_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (phase : h%4096=1285)
    (i j : ℕ) (hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) (hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) :
    P (2^(h+i)-1) ↔ P (2^(h+j)-1) := by
  obtain ⟨y,hy⟩ := six_prepared h phase
  exact merge inv ((hy i hi).trans (hy j hj).symm)

/-- The published 14-tick spaced packet on prepared Mersenne orbits. -/
theorem spaced_prepared (h : ℕ) (phase : h%4096=2043) :
    ∃ y, ∀ i : ℕ, (i=0 ∨ i=1 ∨ i=4 ∨ i=5) →
      shortcutStep^[14] (3^(h+i)-1)=y := by
  obtain ⟨z,hw⟩ := power_shape 14 4096 2043 14395 h phase
    (by decide +kernel) (by decide +kernel) (by decide)
  have e0 : (3:ℕ)^(h+0)-1=14394+2^14*(1*z) := by
    rw [pow_add,hw]
    omega
  have m0 : shortcutStep^[14] (3^(h+0)-1)=641+729*z := by
    rw [e0]
    exact affine 14 14394 1 641 729 (by decide +kernel) (by decide +kernel) z
  have e1 : (3:ℕ)^(h+1)-1=43184+2^14*(3*z) := by
    rw [pow_add,hw]
    omega
  have m1 : shortcutStep^[14] (3^(h+1)-1)=641+729*z := by
    rw [e1]
    exact affine 14 43184 3 641 729 (by decide +kernel) (by decide +kernel) z
  have e4 : (3:ℕ)^(h+4)-1=1165994+2^14*(81*z) := by
    rw [pow_add,hw]
    omega
  have m4 : shortcutStep^[14] (3^(h+4)-1)=641+729*z := by
    rw [e4]
    exact affine 14 1165994 81 641 729 (by decide +kernel) (by decide +kernel) z
  have e5 : (3:ℕ)^(h+5)-1=3497984+2^14*(243*z) := by
    rw [pow_add,hw]
    omega
  have m5 : shortcutStep^[14] (3^(h+5)-1)=641+729*z := by
    rw [e5]
    exact affine 14 3497984 243 641 729 (by decide +kernel) (by decide +kernel) z
  refine ⟨641+729*z,?_⟩
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact m0
  · exact m1
  · exact m4
  · exact m5

theorem spaced_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (phase : h%4096=2043)
    (i j : ℕ) (hi : i=0 ∨ i=1 ∨ i=4 ∨ i=5) (hj : j=0 ∨ j=1 ∨ j=4 ∨ j=5) :
    P (2^(h+i)-1) ↔ P (2^(h+j)-1) := by
  obtain ⟨y,hy⟩ := spaced_prepared h phase
  exact merge inv ((hy i hi).trans (hy j hj).symm)

theorem phase_3_27 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%32=27) : P (L t 3) ↔ P (L t 4) := by
  have ph : (a t-5)%64=29 := by unfold a; omega
  have h := four_labels inv (a t-5) ph 2 1
    (by decide) (by decide)
  unfold L
  rwa [show a t-5+2=a t-3 by unfold a; omega,
    show a t-5+1=a t-4 by unfold a; omega] at h

theorem phase_6_28 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%32=28) : P (L t 6) ↔ P (L t 4) := by
  have ph : (a t-7)%64=29 := by unfold a; omega
  have h := four_labels inv (a t-7) ph 1 3
    (by decide) (by decide)
  unfold L
  rwa [show a t-7+1=a t-6 by unfold a; omega,
    show a t-7+3=a t-4 by unfold a; omega] at h

theorem phase_1_1322 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%2048=1322) : P (L t 1) ↔ P (L t 4) := by
  have ph : (a t-5)%4096=2043 := by unfold a; omega
  have h := spaced_labels inv (a t-5) ph 4 1
    (by decide) (by decide)
  unfold L
  rwa [show a t-5+4=a t-1 by unfold a; omega,
    show a t-5+1=a t-4 by unfold a; omega] at h

theorem phase_1_1807 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%2048=1807) : P (L t 1) ↔ P (L t 4) := by
  have ph : (a t-5)%4096=1285 := by unfold a; omega
  have h := six_labels inv (a t-5) ph 4 1
    (by decide) (by decide)
  unfold L
  rwa [show a t-5+4=a t-1 by unfold a; omega,
    show a t-5+1=a t-4 by unfold a; omega] at h

theorem phase_8_1260 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%2048=1260) : P (L t 8) ↔ P (L t 4) := by
  have ph : (a t-9)%4096=2043 := by unfold a; omega
  have h := spaced_labels inv (a t-9) ph 1 5
    (by decide) (by decide)
  unfold L
  rwa [show a t-9+1=a t-8 by unfold a; omega,
    show a t-9+5=a t-4 by unfold a; omega] at h

theorem phase_8_1745 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%2048=1745) : P (L t 8) ↔ P (L t 4) := by
  have ph : (a t-9)%4096=1285 := by unfold a; omega
  have h := six_labels inv (a t-9) ph 1 5
    (by decide) (by decide)
  unfold L
  rwa [show a t-9+1=a t-8 by unfold a; omega,
    show a t-9+5=a t-4 by unfold a; omega] at h

/-- CRT refinement of any named ternary grade cylinder. -/
theorem nested_phase (p r s : ℕ) :
    ∃ q, ∀ v : ℕ, (r+3^p*(q+2048*v))%2048=s%2048 := by
  obtain ⟨q,hq⟩ := select_grade 2048 p r s (by decide) (by decide)
  refine ⟨q,?_⟩
  intro v
  have hz : (3^p*(2048*v))%2048=0 :=
    Nat.mod_eq_zero_of_dvd ⟨3^p*v,by ring⟩
  rw [show r+3^p*(q+2048*v)=(r+3^p*q)+3^p*(2048*v) by ring,
    Nat.add_mod,hq,hz,Nat.add_zero,Nat.mod_mod]

/-- Every named later-anchor deficit has a cofinal ternary/dyadic
subprogression on which its ordinary label equals the lower prepared label. -/
theorem nested_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (p r n : ℕ) (hn : n=1 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=8) :
    ∃ q, ∀ v : ℕ,
      P (L (r+3^p*(q+2048*v)) n) ↔ P (L (r+3^p*(q+2048*v)) 4) := by
  have use_phase (s : ℕ) (hp : ∀ t, t%2048=s%2048 → (P (L t n) ↔ P (L t 4))) :
      ∃ q, ∀ v : ℕ, P (L (r+3^p*(q+2048*v)) n) ↔
        P (L (r+3^p*(q+2048*v)) 4) := by
    obtain ⟨q,hq⟩ := nested_phase p r s
    exact ⟨q,fun v => hp _ (hq v)⟩
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · apply use_phase 1322
    intro t ht
    exact phase_1_1322 inv t (by omega)
  · apply use_phase 27
    intro t ht
    exact phase_3_27 inv t (by omega)
  · exact ⟨0,fun v => Iff.rfl⟩
  · refine ⟨0,?_⟩
    intro v
    let t := r+3^p*(0+2048*v)
    have adj := TriplingProfile214MersennePurchase.odd_mersenne_successor
      (TriplingProfile214LowFive.ordinary_of_hp inv) (a t-5) (by unfold a; omega)
    rw [show a t-5+1=a t-4 by unfold a; omega] at adj
    exact adj
  · apply use_phase 28
    intro t ht
    exact phase_6_28 inv t (by omega)
  · apply use_phase 1260
    intro t ht
    exact phase_8_1260 inv t (by omega)

/-- Any checked lower entry and paid upper-to-label cylinder in the stated
deficits now yield a nested actual Q receipt. The upper receipt remains
the caller's premise, with no cast of the wallet or of the grade. -/
theorem nested_receipt {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (p r n : ℕ) (hn : n=1 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=8)
    (lower : ∀ t, P (B t) ↔ P (L t 4))
    (upper : ∀ u, P (L (r+3^p*u) n) ↔ P (9*B (r+3^p*u)-1)) :
    ∃ q, ∀ v : ℕ,
      let t := r+3^p*(q+2048*v)
      P (B t) ↔ P (9*B t-1) := by
  obtain ⟨q,hq⟩ := nested_labels inv p r n hn
  refine ⟨q,?_⟩
  intro v
  dsimp only
  exact (lower _).trans ((hq v).symm.trans (upper _))

#print axioms nested_receipt
#print axioms four_prepared
#print axioms six_prepared
#print axioms spaced_prepared
#print axioms phase_3_27
#print axioms phase_6_28
#print axioms phase_1_1322
#print axioms phase_1_1807
#print axioms phase_8_1260
#print axioms phase_8_1745

end CollatzConjecture.PureMersenneMergePackets
