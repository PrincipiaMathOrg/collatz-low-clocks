import Collatz.Community.Ledger.PureHybridLowerTiltCylinderNow
import Collatz.Community.Ledger.PreparedExactWalletNow

namespace CollatzConjecture.PureHybridLowerTightBandNow
open Function Classical TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open PurePreparedLowerAnyClock (W any_clock_lower any_clock_label)
open PurePreparedDensityFiniteNow (grade)
open PreparedExactWalletNow (kappa exact_shrink exact_quarter)
open PureHybridLowerTiltCylinderNow (lower_tilt_cylinders)
noncomputable section
set_option maxHeartbeats 7000000

/-- Minimal rounded dyadic depth at least d within the three attainable
exact price-key residues. No search over grades or words. -/
def tightDepth (d : ℕ) : ℕ :=
  if d%6=1 then d+13 else if d%6=2 then d+20 else
    if d%6=3 ∨ d%6=5 then d+19 else d+18

theorem depth_bounds (d : ℕ) :
    d+13≤tightDepth d ∧ tightDepth d≤d+20 ∧ tightDepth d%2=0 := by
  unfold tightDepth
  split_ifs <;> omega

/-- Exact dyadic tariff room: depth approaches the desired price within
two extra dyadic bits for every d. -/
theorem tight_room (t d : ℕ) (hr : tightDepth d≤a t) :
    let e := a t-tightDepth d
    e%2=0 ∧ e+d+kappa e≤a t ∧ a t<e+(d+3)+kappa e := by
  have ha : a t=812+66*t := rfl
  have hmod : a t%6=2 := by omega
  have hn := depth_bounds d
  let e := a t-tightDepth d
  have hs : e+tightDepth d=a t := by dsimp [e];omega
  have hev : e%2=0 := by omega
  change e%2=0 ∧ e+d+kappa e≤a t ∧ a t<e+(d+3)+kappa e
  refine ⟨hev,?_⟩
  have ht : d%6=0 ∨ d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 := by omega
  rcases ht with h|h|h|h|h|h <;>
    simp [tightDepth,h] at hs <;>
    unfold kappa <;>
    split_ifs <;> omega

theorem tight_band (t d : ℕ) (hd : 2≤d) (hr : tightDepth d+64≤a t) :
    let e := a t-tightDepth d
    2^d*C e<B t ∧ B t<2^(d+3)*C e := by
  let e := a t-tightDepth d
  have he : 64≤e := by dsimp [e];omega
  obtain ⟨hev,hroom,hfail⟩ := tight_room t d (by omega)
  change e%2=0 at hev
  change e+d+kappa e≤a t at hroom
  change a t<e+(d+3)+kappa e at hfail
  have h1 := (exact_shrink t e d he hev hd).mpr hroom
  have h2 : B t≤2^(d+3)*C e := by
    by_contra! hh
    have := (exact_shrink t e (d+3) he hev (by omega)).mp hh
    omega
  have hB : B t%8=4 := by
    have ha : 3≤a t := by unfold a;omega
    have hh : (2:ℕ)^a t=8*2^(a t-3) := by
      conv_lhs => rw [show a t=3+(a t-3) by omega]
      rw [pow_add] <;> norm_num
    have hp : 0<(2:ℕ)^(a t-3) := by positivity
    unfold B
    rw [hh]
    have hbig : 2≤2^(a t-3) := by
      exact Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a t-3 by unfold a;omega)
    omega
  have hC : (2^(d+3)*C e)%8=0 := by
    rw [pow_add]
    change (2^d*8*C e)%8=0
    rw [show 2^d*8*C e=8*(2^d*C e) by ring]
    simp
  refine ⟨h1,lt_of_le_of_ne h2 ?_⟩
  intro hh
  change B t=2^(d+3)*C e at hh
  rw [hh] at hB
  omega

/-- Direct constructive tilted lower cylinder theorem with a tight price
band: upper donor shrink d+3 now suffices for strict nesting. -/
theorem paid_tight_cylinders (d m H b₀ r N : ℕ) (bias : ℝ) (hd : 2≤d)
    (hr : tightDepth d+64≤a r) (hN : N%2=1) (hH : 0<H) (hB : 157≤b₀)
    (hb : 0<bias) (hb' : bias≤1/512)
    (hclock : 16*((9*(m+3)+(tightDepth d-4):ℕ):ℝ)≤bias*(H:ℝ))
    (hsize : 256≤bias^2*(H:ℝ)) :
    let Q := 8*(m+3)+(H+b₀)
    let L := m+3+Q
    ∃ R : Finset ℕ, (∀ j∈R, j<2^Q) ∧
      3/(64*(2:ℝ)^b₀*(1+bias^2)^H)≤1-(R.card:ℝ)/(2:ℝ)^Q ∧
      ∀ i : ℕ, i%2^Q∉R →
        let t := grade m r N i
        let e := a t-tightDepth d
        0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
        2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
        (∃ j : ℕ, j+d≤a t+L ∧ (e%6≠0 → j+d+2≤a t+L) ∧
          shortcutStep^[j] (C e)=shortcutStep^[a t+L] (B t)) ∧
        (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
          TriplingAgreementBelowWith W P (B t) → (P (B t)↔P 1)) := by
  let n := tightDepth d
  let Q := 8*(m+3)+(H+b₀)
  let L := m+3+Q
  have hnb := depth_bounds d
  have hn : 4≤n := by dsimp [n];omega
  obtain ⟨R,hR,hMass,hgood⟩ :=
    lower_tilt_cylinders m H b₀ r N n bias hn (by omega) hN hH hB hb hb' hclock hsize
  refine ⟨R,hR,hMass,?_⟩
  intro i hi
  let t := grade m r N i
  let e := a t-n
  have hge : a r≤a t := by dsimp [t,PurePreparedDensityFiniteNow.grade,a];omega
  have hrT : n+64≤a t := hr.trans hge
  have he : 64≤e := by dsimp [e];omega
  obtain ⟨ev,hroom,_⟩ := tight_room t d (show tightDepth d≤a t by omega)
  change e%2=0 at ev
  change e+d+kappa e≤a t at hroom
  have hx : e+e%2=e := by omega
  obtain ⟨hs,hbig⟩ := tight_band t d hd hrT
  change 2^d*C e<B t at hs
  change B t<2^(d+3)*C e at hbig
  have h4 : 4*C e<B t := by
    have hp : (4:ℕ)≤2^d := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hd
    exact (Nat.mul_le_mul_right (C e) hp).trans_lt hs
  have hq := (exact_quarter t e he ev).mp h4
  have he' : 64≤e+e%2 := by omega
  have hq' : e+e%2+18+2≤a t := by omega
  have hit : shortcutStep^[L] (3^(a t-4)-1)=shortcutStep^[L] (3^e-1) := hgood i hi
  obtain ⟨pos,unit,fee,_,_,phys⟩ := any_clock_lower t e L L 2 (by decide) he' hq' hit
  change 0<C (e+e%2) at pos
  change C (e+e%2)%9=1 at unit
  change W (C (e+e%2))=81000*C (e+e%2) at fee
  change shortcutStep^[((if (e+e%2)%6=0 then 21 else 28)+
      (e+e%2)+L+(if e%2=0 then 0 else 2-L)-
      (if (e+e%2)%6=0 then 8 else 12))] (C (e+e%2))=
    shortcutStep^[a t+L+(if e%2=0 then 0 else 2-L)] (B t) at phys
  rw [hx] at pos unit fee phys
  simp only [ev,if_true,add_zero] at phys
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have hsave : cl+e+L-pl+d≤a t+L := by
    unfold kappa at hroom
    dsimp [cl,pl]
    split_ifs at hroom ⊢ <;> omega
  have hsave2 : e%6≠0 → cl+e+L-pl+d+2≤a t+L := by
    intro hp
    simp [kappa,hp] at hroom
    dsimp [cl,pl]
    simp only [hp,if_false]
    omega
  have feeP : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  have hsmall : C e<B t := by
    have hp : 1≤(2:ℕ)^d := by have := Nat.two_pow_pos d;omega
    have hh := Nat.mul_le_mul_right (C e) hp
    simp only [one_mul] at hh
    exact hh.trans_lt hs
  have cash : W (C (e+e%2))<W (B t) := by rw [hx,fee,feeP];omega
  refine ⟨pos,unit,fee,hs,hbig,⟨cl+e+L-pl,hsave,hsave2,phys⟩,?_⟩
  intro P inv below
  exact any_clock_label inv t e L L 2 (by decide) he' hq' hit below cash

#print axioms depth_bounds
#print axioms tight_room
#print axioms tight_band
#print axioms paid_tight_cylinders
end
end CollatzConjecture.PureHybridLowerTightBandNow
