import Collatz.Community.Ledger.RebookedCrossedKeep33Merge
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.RebookedCrossed33Contraction
open Function

def pair (n : ℕ) : ℕ := 243*n-91

private theorem expand (j a t : ℕ) :
    shortcutStep^[j] (a+2^j*t) = shortcutStep^[j] a + shortcutSlope j a*t :=
  shortcutIterate_add_pow j a t

theorem terminal (t : ℕ) :
    shortcutStep^[12] (1273+4096*t) = shortcutStep^[12] (pair (1273+4096*t)) := by
  have second : pair (1273+4096*t) = 309248+2^12*(243*t) := by unfold pair; omega
  have first : 1273+4096*t = 1273+2^12*t := by rfl
  rw [second, first, expand, expand,
    show shortcutStep^[12] 1273=227 by decide +kernel,
    show shortcutStep^[12] 309248=227 by decide +kernel,
    show shortcutSlope 12 1273=729 by decide +kernel,
    show shortcutSlope 12 309248=3 by decide +kernel]
  omega

theorem contract_left (t : ℕ) :
    shortcutStep^[11] (1177+2048*t) = 140+243*t := by
  rw [show (2048 : ℕ)=2^11 by decide, expand, show shortcutStep^[11] 1177=140 by decide +kernel,
    show shortcutSlope 11 1177=243 by decide +kernel]

theorem contract_right (t : ℕ) :
    shortcutStep^[11] (pair (1177+2048*t)) = pair (140+243*t) := by
  have form : pair (1177+2048*t) = 285920+2^11*(243*t) := by unfold pair; omega
  rw [form, expand, show shortcutStep^[11] 285920=33929 by decide +kernel,
    show shortcutSlope 11 285920=243 by decide +kernel]
  unfold pair
  omega

inductive Chain : ℕ → ℕ → Prop where
  | terminal (t : ℕ) : Chain 0 (1273+4096*t)
  | step {k : ℕ} (t : ℕ) : Chain k (140+243*t) → Chain (k+1) (1177+2048*t)

theorem chain_meets {k n : ℕ} (path : Chain k n) :
    shortcutStep^[12+11*k] n = shortcutStep^[12+11*k] (pair n) := by
  induction path with
  | terminal t => exact terminal t
  | @step k t _ ih =>
    have clock : 12+11*(k+1) = (12+11*k)+11 := by omega
    simp only [clock, iterate_add_apply, contract_left, contract_right]
    simpa only [iterate_add_apply] using ih

theorem first_chain (t : ℕ) : Chain 1 (6880409+8388608*t) := by
  have a : 6880409+8388608*t = 1177+2048*(3359+4096*t) := by omega
  rw [a]
  apply Chain.step
  have b : 140+243*(3359+4096*t) = 1273+4096*(199+243*t) := by omega
  rw [b]
  exact Chain.terminal _

theorem first_chain_no_earlier (t : ℕ) :
    shortcutStep^[22] (6880409+8388608*t) ≠
      shortcutStep^[22] (pair (6880409+8388608*t)) := by
  have second : pair (6880409+8388608*t) = 1671939296+2^22*(486*t) := by
    unfold pair
    omega
  have first : 6880409+8388608*t = 6880409+2^22*(2*t) := by omega
  rw [second, first, expand, expand,
    show shortcutStep^[22] 6880409=290596 by decide +kernel,
    show shortcutStep^[22] 1671939296=96865 by decide +kernel,
    show shortcutSlope 22 6880409=177147 by decide +kernel,
    show shortcutSlope 22 1671939296=243 by decide +kernel]
  omega

def helper (r : ℕ) : ℕ := 1662683312045458+1871953121312243712*r
def normalized (r : ℕ) : ℕ := 4937600802836+5559060566555523*r

theorem normalize_high (r : ℕ) :
    shortcutStep^[29] (9*helper r-1) = normalized r := by
  have input : 9*helper r-1 = 14964149808409121+2^29*(31381059609*r) := by
    unfold helper
    omega
  rw [input, expand,
    show shortcutStep^[29] 14964149808409121=4937600802836 by decide +kernel,
    show shortcutSlope 29 14964149808409121=177147 by decide +kernel]
  unfold normalized
  omega

theorem normalize_low (r : ℕ) :
    shortcutStep^[29] (helper r) = pair (normalized r) := by
  have input : helper r = 1662683312045458+2^29*(3486784401*r) := by
    unfold helper
    omega
  rw [input, expand,
    show shortcutStep^[29] 1662683312045458=1199836995089057 by decide +kernel,
    show shortcutSlope 29 1662683312045458=387420489 by decide +kernel]
  unfold pair normalized
  omega

theorem affine_parameter (t : ℕ) :
    normalized (1892695+8388608*t) =
      6880409+8388608*(1254273193353939+5559060566555523*t) := by
  unfold normalized
  omega

theorem helper_first (t : ℕ) :
    let d := helper (1892695+8388608*t)
    shortcutStep^[52] d = shortcutStep^[52] (9*d-1) ∧
    shortcutStep^[51] d ≠ shortcutStep^[51] (9*d-1) := by
  dsimp only
  have eq := chain_meets (first_chain (1254273193353939+5559060566555523*t))
  have ne := first_chain_no_earlier (1254273193353939+5559060566555523*t)
  constructor
  · rw [show (52 : ℕ)=23+29 by rfl, iterate_add_apply, iterate_add_apply,
      normalize_low, normalize_high, affine_parameter]
    exact eq.symm
  · rw [show (51 : ℕ)=22+29 by rfl, iterate_add_apply, iterate_add_apply,
      normalize_low, normalize_high, affine_parameter]
    exact Ne.symm ne

theorem terminal_prev (t : ℕ) :
    shortcutStep^[11] (1273+4096*t) ≠ shortcutStep^[11] (pair (1273+4096*t)) := by
  have second : pair (1273+4096*t) = 309248+2^11*(486*t) := by unfold pair; omega
  have first : 1273+4096*t = 1273+2^11*(2*t) := by omega
  rw [second, first, expand, expand,
    show shortcutStep^[11] 1273=454 by decide +kernel,
    show shortcutStep^[11] 309248=151 by decide +kernel,
    show shortcutSlope 11 1273=729 by decide +kernel,
    show shortcutSlope 11 309248=1 by decide +kernel]
  omega

theorem chain_prev {k n : ℕ} (path : Chain k n) :
    shortcutStep^[11+11*k] n ≠ shortcutStep^[11+11*k] (pair n) := by
  induction path with
  | terminal t => exact terminal_prev t
  | @step k t _ ih =>
    have clock : 11+11*(k+1) = (11+11*k)+11 := by omega
    simp only [clock, iterate_add_apply, contract_left, contract_right]
    simpa only [iterate_add_apply] using ih

def period (k : ℕ) : ℕ := 4096*2048^k

private theorem affine_pullback {m a e s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (coprime : Nat.Coprime s m) :
    ∃ b u : ℕ, ∀ t : ℕ, e+s*(b+m*t)=a+m*(u+s*t) := by
  have em : e ≤ m*e := Nat.le_mul_of_pos_left e hm
  let target := a+m*e-e
  have target_eq : e+target=a+m*e := by unfold target; omega
  obtain ⟨b, _, hb⟩ := Nat.exists_mul_mod_eq_of_coprime target coprime (Nat.ne_of_gt hm)
  let b' := b+m*a
  have scale_b : s*b' = s*b+m*(s*a) := by
    simp only [b', Nat.mul_add, Nat.mul_left_comm]
  have residue : s*b' ≡ target [MOD m] := by
    change (s*b')%m=target%m
    rw [scale_b, Nat.add_mul_mod_self_left, hb]
  have modA : e+s*b' ≡ a [MOD m] := by
    have shifted := residue.add_left e
    rw [target_eq] at shifted
    have base : a+m*e ≡ a [MOD m] := Nat.add_mul_mod_self_left a m e
    exact shifted.trans base
  have am : a ≤ m*a := Nat.le_mul_of_pos_left a hm
  have mb : m*a ≤ b' := by unfold b'; omega
  have sb : b' ≤ s*b' := Nat.le_mul_of_pos_left b' hs
  have above : a ≤ e+s*b' := by omega
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add above).mp modA.symm
  refine ⟨b', u, fun t => ?_⟩
  rw [Nat.mul_add, ← Nat.add_assoc, hu, Nat.mul_add, Nat.mul_left_comm s m, Nat.add_assoc]

theorem chain_progression (k : ℕ) :
    ∃ a : ℕ, ∀ t : ℕ, Chain k (a+period k*t) := by
  induction k with
  | zero => exact ⟨1273, fun t => Chain.terminal t⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    have positive : 0<period k := by unfold period; positivity
    have coprime : Nat.Coprime 243 (period k) :=
      (by decide : Nat.Coprime 243 4096).mul_right
        ((by decide : Nat.Coprime 243 2048).pow_right k)
    obtain ⟨b, u, eq⟩ := affine_pullback (a:=a) (e:=140) positive (by decide : 0<243) coprime
    refine ⟨1177+2048*b, fun t => ?_⟩
    have stride : period (k+1) = 2048*period k := by simp only [period, pow_succ]; ac_rfl
    have split : (1177+2048*b)+period (k+1)*t = 1177+2048*(b+period k*t) := by
      simp only [stride, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    rw [split]
    apply Chain.step
    rw [eq]
    exact ha _

theorem normalized_chain_progression (k : ℕ) :
    ∃ r : ℕ, ∀ t : ℕ, Chain k (normalized (r+period k*t)) := by
  obtain ⟨a, ha⟩ := chain_progression k
  have positive : 0<period k := by unfold period; positivity
  have coprime : Nat.Coprime 5559060566555523 (period k) :=
    (by decide : Nat.Coprime 5559060566555523 4096).mul_right
      ((by decide : Nat.Coprime 5559060566555523 2048).pow_right k)
  obtain ⟨r, u, eq⟩ :=
    affine_pullback (a:=a) (e:=4937600802836) positive (by decide : 0<5559060566555523) coprime
  refine ⟨r, fun t => ?_⟩
  unfold normalized
  rw [eq]
  exact ha _

theorem helper_chains {k r : ℕ} (path : Chain k (normalized r)) :
    shortcutStep^[41+11*k] (helper r) = shortcutStep^[41+11*k] (9*helper r-1) ∧
    shortcutStep^[40+11*k] (helper r) ≠ shortcutStep^[40+11*k] (9*helper r-1) := by
  constructor
  · have clock : 41+11*k = (12+11*k)+29 := by omega
    simp only [clock, iterate_add_apply, normalize_low, normalize_high]
    simpa only [iterate_add_apply] using (chain_meets path).symm
  · have clock : 40+11*k = (11+11*k)+29 := by omega
    simp only [clock, iterate_add_apply, normalize_low, normalize_high]
    simpa only [iterate_add_apply] using Ne.symm (chain_prev path)

private def parameter (r : ℕ) : ℕ := 17+19683*r

abbrev caller (r : ℕ) : ℕ := Original54Crossed.B 33 (parameter r)
def callerIndex (r : ℕ) : ℕ := 19222314930927+21641687369515008*r

theorem caller_row (r : ℕ) : caller r = 82+288*callerIndex r := by
  change 152817770515762+316659348799488*(17+19683*r) = _
  unfold callerIndex
  omega

private theorem donor_eq (r : ℕ) : Original54Crossed.D 33 (parameter r) = helper r := by
  change 45897097428370+95105071448064*(17+19683*r) = _
  unfold helper
  omega

theorem transport_iff (r j : ℕ) (hj : 29 ≤ j) :
    (shortcutStep^[j+16] (caller r) = shortcutStep^[j+16] (9*caller r-1)) ↔
    (shortcutStep^[j] (helper r) = shortcutStep^[j] (9*helper r-1)) := by
  obtain ⟨high, low⟩ := Original54Crossed.contacts 33 (parameter r)
  change shortcutStep^[33] (9*caller r-1) = shortcutStep^[17] (Original54Crossed.D 33 (parameter r)) at high
  change shortcutStep^[45] (caller r) = shortcutStep^[29] (9*Original54Crossed.D 33 (parameter r)-1) at low
  rw [donor_eq] at high low
  have highClock : j-17+33 = j+16 := by omega
  have lowClock : j-29+45 = j+16 := by omega
  have highDonor : j-17+17 = j := by omega
  have lowDonor : j-29+29 = j := by omega
  have H := congrArg (shortcutStep^[j-17]) high
  have L := congrArg (shortcutStep^[j-29]) low
  simp only [← iterate_add_apply, highClock, highDonor] at H
  simp only [← iterate_add_apply, lowClock, lowDonor] at L
  exact ⟨fun eq => H.symm.trans (eq.symm.trans L),
    fun eq => L.trans (eq.symm.trans H.symm)⟩

theorem caller_chains {k r : ℕ} (path : Chain k (normalized r)) :
    shortcutStep^[57+11*k] (caller r) = shortcutStep^[57+11*k] (9*caller r-1) ∧
    ∀ j < 57+11*k,
      shortcutStep^[j] (caller r) ≠ shortcutStep^[j] (9*caller r-1) := by
  obtain ⟨eq, ne⟩ := helper_chains path
  have time : 57+11*k=(41+11*k)+16 := by omega
  have prevTime : 56+11*k=(40+11*k)+16 := by omega
  have earlier : shortcutStep^[56+11*k] (caller r) ≠ shortcutStep^[56+11*k] (9*caller r-1) := by
    rw [prevTime]
    exact fun e => ne ((transport_iff r _ (by omega)).mp e)
  constructor
  · rw [time]
    exact (transport_iff r _ (by omega)).mpr eq
  · intro j hj e
    have later := congrArg (shortcutStep^[56+11*k-j]) e
    have time' : 56+11*k-j+j=56+11*k := by omega
    simp only [← iterate_add_apply, time'] at later
    exact earlier later

theorem first_merge_progressions (k : ℕ) :
    ∃ r, ∀ t, let b := caller (r+period k*t)
      shortcutStep^[57+11*k] b = shortcutStep^[57+11*k] (9*b-1) ∧
      ∀ j < 57+11*k, shortcutStep^[j] b ≠ shortcutStep^[j] (9*b-1) := by
  obtain ⟨r, hr⟩ := normalized_chain_progression k
  exact ⟨r, fun t => caller_chains (hr t)⟩

theorem paid_progressions (W : ℕ → ℕ) (k : ℕ) :
    ∃ r, ∀ t, Row314CommonRank.Paid W (callerIndex (r+period k*t)) := by
  obtain ⟨r, hr⟩ := first_merge_progressions k
  refine ⟨r, fun t => Or.inl ⟨57+11*k, ?_⟩⟩
  exact by simpa only [caller_row] using (hr t).1

#print axioms first_merge_progressions
#print axioms paid_progressions
#print axioms normalized_chain_progression
#print axioms helper_chains
#print axioms chain_meets
#print axioms helper_first
end CollatzConjecture.RebookedCrossed33Contraction
