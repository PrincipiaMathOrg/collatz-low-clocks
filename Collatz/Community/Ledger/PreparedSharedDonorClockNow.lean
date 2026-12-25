import Collatz.Community.Ledger.PreparedDownshiftEvenBudgetNow
import Collatz.Community.Ledger.PurePreparedLowerAnyClock

namespace CollatzConjecture.PreparedSharedDonorClockNow
open Function
open PreparedMersenneClockSync (signedCarry)
open PreparedDownshiftEvenBudgetNow
set_option maxHeartbeats 5000000

/-- A prepared upper contact needs at least five source even ticks.
The bound is independent of the adaptive target exponent. -/
theorem upper_even_budget (t h H J : ℕ) (hh : 1≤h)
    (wedge : 49*max H J≤15420+1260*t)
    (hit : shortcutStep^[H] (3^(517+42*t)-17)=shortcutStep^[J] (3^h-1)) :
    5≤H-shortcutOddCount H (3^(517+42*t)-17) := by
  obtain ⟨hs,_,hc,_,_⟩ := PreparedMersenneClockSync.pure_upper t h H J wedge hit
  subst J
  let b := 517+42*t
  let x := (3:ℕ)^b-17
  let z := shortcutStep^[H] x
  let o := shortcutOddCount H x
  let E := H-o
  have hd : (17:ℕ)≤3^b :=
    (by decide : (17:ℕ)≤3^3).trans (Nat.pow_le_pow_right (by decide) (by dsimp [b];omega))
  have hx : x+17=3^b := by dsimp [x];omega
  have hb : signedCarry b 17 H≤1 :=
    hc.trans_le (PreparedUpperNegativeCarryCodeNow.mersenne_debt h H hh)
  unfold signedCarry at hb
  change (3:ℤ)^(b+o)-(2:ℤ)^H*(z:ℤ)≤1 at hb
  have hlead : (3:ℤ)^(b+o)≤(2:ℤ)^H*(z:ℤ)+1 := by linarith
  have hnat : 3^(b+o)≤2^H*z+1 := by exact_mod_cast hlead
  have hp : 3^o*x+17*3^o=(3:ℕ)^(b+o) := by
    rw [show 17*3^o=3^o*17 by ring,←Nat.mul_add,hx,pow_add]
    ring
  have carry := DirectCountSensitiveCarry.carry H x
  change 2^H*(z+1)≤3^o*(x+2^E) at carry
  change 5≤E
  by_contra! hn
  have hpow : (2:ℕ)^E≤16 :=
    (Nat.pow_le_pow_right (by decide) (show E≤4 by omega)).trans (by decide)
  have hh1 : 1≤(2:ℕ)^H := by
    have hp : 0<(2:ℕ)^H := by positivity
    omega
  have hh2 : 1≤(3:ℕ)^o := by
    have hp : 0<(3:ℕ)^o := by positivity
    omega
  nlinarith only [Nat.mul_le_mul_left (3^o) hpow,hp,hnat,carry,hh1,hh2]

/-- A shared rounded Mersenne target must have a linear residual
horizon. Both independent contact clocks are allowed, synchronized
by the existing checked wedge. -/
theorem shared_clock (t hL hU HL JL HU JU M : ℕ)
    (posL : 1≤hL) (posU : 1≤hU)
    (capL : max HL JL≤M) (capU : max HU JU≤M)
    (wedge : 49*M≤15420+1260*t)
    (same : hL+hL%2=hU+hU%2)
    (lo : shortcutStep^[HL] (3^(808+66*t)-1)=shortcutStep^[JL] (3^hL-1))
    (hi : shortcutStep^[HU] (3^(517+42*t)-17)=shortcutStep^[JU] (3^hU-1)) :
    5617+456*t<31*M := by
  let p := 808+66*t
  let b := 517+42*t
  let G := 291+24*t
  have hG : p=b+G := by dsimp [p,b,G];omega
  have wl : 49*max HL JL≤24180+1980*t := by omega
  have wu : 49*max HU JU≤15420+1260*t := by omega
  have evenU := upper_even_budget t hU HU JU posU wu hi
  obtain ⟨heL,countL,_,_,_⟩ := PreparedMersenneClockSync.pure_lower t hL HL JL wl lo
  obtain ⟨heU,countU,_,_,_⟩ := PreparedMersenneClockSync.pure_upper t hU HU JU wu hi
  subst JL
  subst JU
  let oL := shortcutOddCount HL (3^p-1)
  let oU := shortcutOddCount HU (3^b-17)
  let E := HL-oL
  have cL : HL≤M := by simpa using capL
  have cU : HU≤M := by simpa using capU
  change p+oL=hL+shortcutOddCount HL (3^hL-1) at countL
  change b+oU=hU+shortcutOddCount HU (3^hU-1) at countU
  change 5≤HU-oU at evenU
  have hUbound : hU≤b+oU := by omega
  have hLbound : hL≤hU+1 := by omega
  by_cases regime : M≤G+2
  · let δ := p-hL
    have shift : hL+δ=p := by dsimp [δ];omega
    have dmin : G+4≤M+δ := by dsimp [δ];omega
    have hδ : 2≤δ := by omega
    have hK : 0<HL := by
      have := shortcutOddCount_le HL (3^hL-1)
      omega
    have hp : 1≤(3:ℕ)^p := by
      have hp : 0<(3:ℕ)^p := by positivity
      omega
    have hO : 0<oL := by
      by_contra! h0
      have hs := zero_odd_scale HL (3^p-1) (by dsimp [oL] at h0;omega)
      change shortcutStep^[HL] (3^p-1)=shortcutStep^[HL] (3^hL-1) at lo
      rw [lo] at hs
      have scaled : 2^0*shortcutStep^[0] (3^p-1)=2^HL*shortcutStep^[HL] (3^hL-1) := by
        simpa using hs.symm
      have c0 : p+shortcutOddCount 0 (3^p-1)=hL+shortcutOddCount HL (3^hL-1) := by
        simp [shortcutOddCount]
        omega
      have bad := prefix_even_budget p hL 1 0 HL δ hK hp shift hδ scaled c0
      simp [shortcutOddCount] at bad <;> omega
    have budget := even_budget p hL 1 HL δ hK hp shift lo countL
    change 1+3^δ≤2^E at budget
    have hE : E≤M-1 := by dsimp [E];omega
    have hpow : (3:ℕ)^δ<2^(M-1) :=
      (show (3:ℕ)^δ<2^E by omega).trans_le (Nat.pow_le_pow_right (by decide) hE)
    have h12 : ((3:ℕ)^δ)^12<((2:ℕ)^(M-1))^12 :=
      Nat.pow_lt_pow_left hpow (by decide)
    have h19 : ((2:ℕ)^19)^δ≤((3:ℕ)^12)^δ :=
      Nat.pow_le_pow_left (by decide) δ
    rw [←pow_mul,←pow_mul] at h12
    rw [←pow_mul,←pow_mul] at h19
    have h19' : (2:ℕ)^(19*δ)≤3^(δ*12) := by
      rw [Nat.mul_comm δ 12]
      exact h19
    have hp' : (2:ℕ)^(19*δ)<2^((M-1)*12) := h19'.trans_lt h12
    have hn : 19*δ<(M-1)*12 := by
      by_contra! hbad
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hbad)) hp'
    dsimp [G] at dmin
    omega
  · dsimp [G] at regime
    omega

open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)

/-- Equal rounded Mersenne exponents construct a *single* exact-W1
quarter helper for both arms. No Below assumption is needed just to
obtain both physical contact witnesses. -/
theorem shared_physical (t hL hU HL JL HU JU : ℕ)
    (floor : 64≤hL+hL%2) (room : hL+hL%2+20≤a t)
    (same : hL+hL%2=hU+hU%2)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[JL] (3^hL-1))
    (hi : shortcutStep^[HU] (3^(PureUpperMersenneEntry.b t)-17)=shortcutStep^[JU] (3^hU-1)) :
    ∃ c : ℕ, 0<c ∧ c%9=1 ∧ EvenCoverActualParent.W c=81000*c ∧ 4*c<B t ∧
      (∃ i j : ℕ, shortcutStep^[i] c=shortcutStep^[j] (B t)) ∧
      (∃ i j : ℕ, shortcutStep^[i] c=shortcutStep^[j] (9*B t-1)) := by
  have floorU : 64≤hU+hU%2 := by omega
  have roomU : hU+hU%2+20≤a t := by omega
  obtain ⟨pos,unit,fee,shrink,_,contactL⟩ :=
    PurePreparedLowerAnyClock.any_clock_prepared t (B t) (3^(a t-4)-1)
      hL HL JL 2 (by decide) floor room (PurePreparedLowerAnyClock.lower_exit t) lo
  obtain ⟨_,_,_,_,_,contactU⟩ :=
    PurePreparedLowerAnyClock.any_clock_prepared t (9*B t-1)
      (3^(PureUpperMersenneEntry.b t)-17) hU HU JU 2 (by decide)
      floorU roomU (PureUpperMersenneEntry.upper_exit t) hi
  refine ⟨C (hL+hL%2),pos,unit,fee,shrink,⟨_,_,contactL⟩,?_⟩
  exact ⟨_,_,by rw [same];exact contactU⟩

#print axioms shared_physical
#print axioms upper_even_budget
#print axioms shared_clock
end CollatzConjecture.PreparedSharedDonorClockNow
