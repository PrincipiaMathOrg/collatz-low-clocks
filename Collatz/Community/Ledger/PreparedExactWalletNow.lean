import Collatz.Community.Ledger.PurePreparedLowerAnyClock

namespace CollatzConjecture.PreparedExactWalletNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C K D)
open PurePreparedLowerAnyClock (W any_clock_label any_clock_prepared_label)
set_option maxHeartbeats 5000000

private theorem pow_mono {i j : ℕ} (h : i≤j) : (2:ℕ)^i≤2^j :=
  Nat.pow_le_pow_right (by decide) h

private theorem pow_floor {e : ℕ} (he : 64≤e) : (2048:ℕ)≤2^e :=
  (by decide : (2048:ℕ)≤2^11).trans (pow_mono (by omega))

private theorem small_form (e : ℕ) (he : 64≤e) (h : e%6=0) :
    C e+325=8192*2^e := by
  have hf := pow_floor he
  unfold C
  rw [show K e=8192 by simp [K,h],show D e=325 by simp [D,h]]
  omega

private theorem large_form (e : ℕ) (he : 64≤e) (ev : e%2=0) (h : e%6≠0) :
    C e+1541=196608*2^e := by
  have hf := pow_floor he
  have hphase : e%6=2 ∨ e%6=4 := by omega
  rcases hphase with h'|h' <;>
    unfold C <;>
    rw [show K e=196608 by simp [K,h'],show D e=1541 by simp [D,h']] <;>
    omega

def kappa (e : ℕ) : ℕ := if e%6=0 then 13 else 18

/-- Exact dyadic shrink predicate (not only sufficient room). -/
theorem exact_shrink (t e d : ℕ) (he : 64≤e) (ev : e%2=0) (hd : 2≤d) :
    2^d*C e<B t ↔ e+d+kappa e≤a t := by
  by_cases h : e%6=0
  · have form := small_form e he h
    have hf := pow_floor he
    have hL : (2:ℕ)^(e+12)≤C e := by
      rw [pow_add]
      norm_num
      omega
    have hU : C e+325=(2:ℕ)^(e+13) := by
      rw [pow_add]
      norm_num
      omega
    have hdpos : 1≤(2:ℕ)^d := by have hp := Nat.two_pow_pos d;omega
    rw [kappa,if_pos h]
    constructor
    · intro hs
      by_contra! hroom
      have hw := pow_mono (show a t≤d+(e+12) by omega)
      rw [pow_add (2:ℕ) d (e+12)] at hw
      have hm := Nat.mul_le_mul_left (2^d) hL
      unfold B at hs
      omega
    · intro room
      have hw := pow_mono (show d+(e+13)≤a t by omega)
      rw [pow_add (2:ℕ) d (e+13)] at hw
      have hm := congrArg (fun n : ℕ => 2^d*n) hU
      rw [Nat.mul_add] at hm
      unfold B
      omega
  · have form := large_form e he ev h
    have hf := pow_floor he
    have hL : (2:ℕ)^(e+17)≤C e := by
      rw [pow_add]
      norm_num
      omega
    rw [kappa,if_neg h]
    constructor
    · intro hs
      by_contra! hroom
      have hw := pow_mono (show a t≤d+(e+17) by omega)
      rw [pow_add (2:ℕ) d (e+17)] at hw
      have hm := Nat.mul_le_mul_left (2^d) hL
      unfold B at hs
      omega
    · intro room
      have hs := PureMersenneUpperDonor.even_shrink t e he ev (by omega)
      exact (Nat.mul_le_mul_right _ (pow_mono (show d≤a t-e-18 by omega))).trans_lt hs

/-- At d=2 the grade residue forces the same even-exponent threshold
in both size classes. -/
theorem exact_quarter (t e : ℕ) (he : 64≤e) (ev : e%2=0) :
    4*C e<B t ↔ e+20≤a t := by
  have h := exact_shrink t e 2 he ev (by decide)
  change 4*C e<B t ↔ e+2+kappa e≤a t at h
  rw [h]
  unfold kappa
  by_cases hp : e%6=0
  · rw [if_pos hp]
    unfold a
    omega
  · rw [if_neg hp]

private theorem same_order (u e k D : ℕ) (hk : 1≤k)
    (hu : C u+D=k*2^u) (he : C e+D=k*2^e) :
    C u<C e ↔ u<e := by
  constructor
  · intro h
    by_contra! hb
    have hm := Nat.mul_le_mul_left k (pow_mono hb)
    omega
  · intro h
    have hm := Nat.mul_le_mul_left k (pow_mono (show u+1≤e by omega))
    rw [pow_succ] at hm
    have hpos : 0<k*2^u := Nat.mul_pos (by omega) (Nat.two_pow_pos u)
    rw [←mul_assoc] at hm
    omega

private theorem small_large (u e : ℕ) (hu : 64≤u) (he : 64≤e)
    (vu : u%2=0) (ve : e%2=0) (su : u%6=0) (le : e%6≠0) :
    (C u<C e ↔ u≤e+4) ∧ (C e<C u ↔ e+6≤u) := by
  have fu := small_form u hu su
  have fe := large_form e he ve le
  have hsmall : u≤e+4 → C u<C e := by
    intro h
    have hm := Nat.mul_le_mul_left 8192 (pow_mono h)
    rw [pow_add] at hm
    norm_num at hm
    have hf := pow_floor he
    omega
  have hlarge : e+6≤u → C e<C u := by
    intro h
    have hm := Nat.mul_le_mul_left 8192 (pow_mono h)
    rw [pow_add (2:ℕ) e 6] at hm
    norm_num at hm
    have hf := pow_floor he
    omega
  constructor
  · constructor
    · intro h
      by_contra! hb
      exact (not_lt_of_gt (hlarge (by omega))) h
    · exact hsmall
  · constructor
    · intro h
      by_contra! hb
      exact (not_lt_of_gt (hsmall (by omega))) h
    · exact hlarge

/-- Three exact cases for the strict order of two rounded-even wallets. -/
theorem exact_order (u e : ℕ) (hu : 64≤u) (he : 64≤e)
    (vu : u%2=0) (ve : e%2=0) :
    C u<C e ↔
      if u%6=0 then (if e%6=0 then u<e else u≤e+4)
      else (if e%6=0 then u+6≤e else u<e) := by
  by_cases su : u%6=0 <;> by_cases se : e%6=0
  · rw [if_pos su,if_pos se]
    exact same_order u e 8192 325 (by decide) (small_form u hu su) (small_form e he se)
  · rw [if_pos su,if_neg se]
    exact (small_large u e hu he vu ve su se).1
  · rw [if_neg su,if_pos se]
    exact (small_large e u he hu ve vu se su).2
  · rw [if_neg su,if_neg se]
    exact same_order u e 196608 1541 (by decide) (large_form u hu vu su) (large_form e he ve se)

/-- Exact wallet comparison replaces the conservative exponent gap.
The upper exponent can be larger than the lower exponent. -/
theorem exact_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t hL hU HL JL HU JU : ℕ)
    (fL : 64≤hL+hL%2) (fU : 64≤hU+hU%2)
    (room : hL+hL%2+20≤a t)
    (cmp : C (hU+hU%2)<C (hL+hL%2))
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[JL] (3^hL-1))
    (hi : shortcutStep^[HU] (3^(PureUpperMersenneEntry.b t)-17)=shortcutStep^[JU] (3^hU-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (hU+hU%2))<W (C (hL+hL%2)) ∧ W (C (hL+hL%2))<W (B t) ∧
      (P (B t) ↔ P (9*B t-1)) := by
  let eL := hL+hL%2
  let eU := hU+hU%2
  change C eU<C eL at cmp
  have evL : eL%2=0 := by dsimp [eL];omega
  have evU : eU%2=0 := by dsimp [eU];omega
  have sl := (exact_quarter t eL fL evL).mpr room
  have su : 4*C eU<B t := by
    have h := Nat.mul_lt_mul_of_pos_left cmp (by decide : 0<4)
    exact h.trans sl
  have roomU := (exact_quarter t eU fU evU).mp su
  have lf := (PureMersenneUpperDonor.even_fee eL fL evL).2.2
  have uf := (PureMersenneUpperDonor.even_fee eU fU evU).2.2
  have bl := PureIntegerRelayTail.parent_fee t
  have cashL : W (C eL)<W (B t) := by
    change EvenCoverActualParent.W (C eL)<EvenCoverActualParent.W (B t)
    rw [lf,bl]
    omega
  have cashU : W (C eU)<W (C eL) := by
    change EvenCoverActualParent.W (C eU)<EvenCoverActualParent.W (C eL)
    rw [uf,lf]
    exact Nat.mul_lt_mul_of_pos_left cmp (by decide)
  have own : TriplingAgreementBelowWith W P (C eL) := by
    intro x hx hu hw
    exact below x hx hu (hw.trans cashL)
  have l := any_clock_label inv t hL HL JL 2 (by decide) fL room lo below cashL
  have u := any_clock_prepared_label inv t (9*B t-1)
    (3^(PureUpperMersenneEntry.b t)-17) hU HU JU 2 (by decide) fU roomU
    (PureUpperMersenneEntry.upper_exit t) hi own cashU
  exact ⟨cashU,cashL,l.trans u.symm⟩

#print axioms exact_shrink
#print axioms exact_quarter
#print axioms exact_order
#print axioms exact_joint
end CollatzConjecture.PreparedExactWalletNow
