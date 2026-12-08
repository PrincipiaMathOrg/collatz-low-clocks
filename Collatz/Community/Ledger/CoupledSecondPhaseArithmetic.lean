import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Standalone second-phase two-block obstruction

This native-check candidate contains only narrow Mathlib imports and
explicit natural-number block endpoint equations. It concatenates frozen,
locally checked arithmetic components without changing their proofs.
Canonical shortcut and mixed-descent authors, C5's forward normalization,
and C9's genuine inverse-block construction retain their original credit.
Coupled algebra/terminal constraints: key-soundness helper; finite scalar
guards and assembly: coordinating root; odd-budget and zero-terminal
arithmetic: interfaces helper. All support the same held remaining_mergers
card. No convergence or coverage assertion is assumed or proved here.
Only finite block-length constants, never starts or trajectories, are
kernel-enumerated. Shared submission/publication belongs to the root.
-/


/-! Frozen arithmetic component: CoupledExitResonance.lean
Original full-source SHA-256: 58ab7b42d9d80e048a14daf6040c6e93cbc961c1cb640feec115a0949103449f
Local imports and constructor-only consumers are omitted. -/

/-!
Coupling the genuine forward second-exit identity with the genuine
two-block incoming identity forces a ternary resonance on constants
depending only on block lengths. Positive-side congruences avoid any
truncated subtraction or sign premise. No orbit coverage, finite
convergence or nonmerger hypothesis is introduced.
-/

namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations

def coupledLeft (b q r s : ℕ) : ℕ := 2^(q+r+s)*3^b

def coupledRight (b q r s : ℕ) : ℕ :=
  2^(b+1)*(2^(q+r)*(2^s-1)+3^r*(2^q-1))

/-- Clear the endpoint denominator while retaining both affine
corrections. The input identities are precisely the forward equation
and C9's unchanged two-block constructor equation. -/
theorem coupled_exit_balance {a b p q r s u y z : ℕ}
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hincoming : 3^(p+r)*(z+1)+2^p*3^r*(2^q-1)=
      2^(p+q+r)*(2^s*y+1)) :
    2^(b+1)*3^(p+r)*(z+1)+2^p*coupledRight b q r s =
      2^p*coupledLeft b q r s+2^(p+q+r+s)*3^(a+b)*u := by
  have hs : 1≤(2:ℕ)^s := by
    have hp : 0<(2:ℕ)^s := Nat.pow_pos (by decide)
    omega
  have hshift : 2^s*y+1+(2^s-1)=2^s*(y+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hshifted :
      3^(p+r)*(z+1)+2^p*3^r*(2^q-1)+2^(p+q+r)*(2^s-1)=
        2^(p+q+r+s)*(y+1) := by
    calc
      _ = 2^(p+q+r)*(2^s*y+1)+2^(p+q+r)*(2^s-1) := by
        rw [hincoming]
      _ = 2^(p+q+r)*(2^s*y+1+(2^s-1)) := by ring
      _ = 2^(p+q+r)*(2^s*(y+1)) := by rw [hshift]
      _ = _ := by rw [pow_add];ring
  calc
    _ = 2^(b+1)*(3^(p+r)*(z+1)+2^p*3^r*(2^q-1)+
        2^(p+q+r)*(2^s-1)) := by
      unfold coupledRight
      simp only [pow_add]
      ring
    _ = 2^(b+1)*(2^(p+q+r+s)*(y+1)) := by rw [hshifted]
    _ = 2^(p+q+r+s)*(2^(b+1)*(y+1)) := by ring
    _ = 2^(p+q+r+s)*(3^b*(3^a*u+1)) := by rw [hforward]
    _ = _ := by
      unfold coupledLeft
      simp only [pow_add]
      ring

/-- Every common ternary divisor of the total forward and incoming
odd-count powers must divide the signed constant difference; the
equivalent positive-side statement needs no sign convention. -/
theorem coupled_exit_modEq {a b p q r s u y z : ℕ}
    (k : ℕ) (hkP : k≤p+r) (hkA : k≤a+b)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hincoming : 3^(p+r)*(z+1)+2^p*3^r*(2^q-1)=
      2^(p+q+r)*(2^s*y+1)) :
    Nat.ModEq (3^k) (coupledLeft b q r s) (coupledRight b q r s) := by
  have hbalance := coupled_exit_balance hforward hincoming
  have hz : (3:ℕ)^k ∣ 2^(b+1)*3^(p+r)*(z+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 hkP) _) _
  have hu : (3:ℕ)^k ∣ 2^(p+q+r+s)*3^(a+b)*u :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 hkA) _) _
  have hzm := Nat.mod_eq_zero_of_dvd hz
  have hum := Nat.mod_eq_zero_of_dvd hu
  have hscaled : Nat.ModEq (3^k) (2^p*coupledLeft b q r s)
      (2^p*coupledRight b q r s) := by
    unfold Nat.ModEq
    calc
      _ = (2^p*coupledLeft b q r s+2^(p+q+r+s)*3^(a+b)*u)%(3^k) := by
        rw [Nat.add_mod,hum,Nat.add_zero,Nat.mod_mod]
      _ = (2^(b+1)*3^(p+r)*(z+1)+2^p*coupledRight b q r s)%(3^k) :=
        congrArg (fun t : ℕ => t%(3^k)) hbalance.symm
      _ = _ := by rw [Nat.add_mod,hzm,Nat.zero_add,Nat.mod_mod]
  have hcop : Nat.Coprime ((3:ℕ)^k) (2^p) :=
    Nat.Coprime.pow k p (by decide : Nat.Coprime 3 2)
  exact Nat.ModEq.cancel_left_of_coprime hcop hscaled

/-- The generic common-exponent version. -/
theorem coupled_exit_min_modEq {a b p q r s u y z : ℕ}
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hincoming : 3^(p+r)*(z+1)+2^p*3^r*(2^q-1)=
      2^(p+q+r)*(2^s*y+1)) :
    Nat.ModEq (3^(min (p+r) (a+b)))
      (coupledLeft b q r s) (coupledRight b q r s) :=
  coupled_exit_modEq _ (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    hforward hincoming

/-- Direct interface for a finite block-length nonresonance certificate. -/
theorem coupled_exit_bplus5_modEq {a b p q r s u y z : ℕ}
    (hP : b+5≤p+r) (hA : b+5≤a+b)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hincoming : 3^(p+r)*(z+1)+2^p*3^r*(2^q-1)=
      2^(p+q+r)*(2^s*y+1)) :
    Nat.ModEq (3^(b+5)) (coupledLeft b q r s) (coupledRight b q r s) :=
  coupled_exit_modEq _ hP hA hforward hincoming


end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations




/-! Frozen arithmetic component: FiniteCoupledResonance.lean
Original full-source SHA-256: 0b5469cc0ccf200cd361e5eae8671788d7306ab3d148b911336e71335d3ef5d6
Local imports and constructor-only consumers are omitted. -/

/-!
Finite length-parameter certificates only. These do not enumerate starting
values or trajectories. They obstruct an entire cofactor-independent
resonance in the actual two-run/two-block comparison.
-/
namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 16000000

def coupledCore (q r s : ℕ) : ℕ :=
  2^(q+r)*(2^s-1)+3^r*(2^q-1)

theorem terminal_six_guard : ∀ s : Fin 175,
    ¬(3:ℕ)^6 ∣ 2^(s.val+1)-1 := by decide +kernel

theorem core_ten_guard : ∀ s : Fin 175, ∀ r : Fin 5,
    3^(r.val+1) ∣ 2^(s.val+1)-1 → ∀ q : Fin 111,
      ¬(3:ℕ)^10 ∣ coupledCore (q.val+1) (r.val+1) (s.val+1) := by decide +kernel

theorem small_b_guard : ∀ s : Fin 175, ∀ r : Fin 5,
    3^(r.val+1) ∣ 2^(s.val+1)-1 → ∀ q : Fin 111, ∀ i : Fin 4,
      ¬Nat.ModEq ((3:ℕ)^(i.val+11))
        (coupledLeft (i.val+6) (q.val+1) (r.val+1) (s.val+1))
        (coupledRight (i.val+6) (q.val+1) (r.val+1) (s.val+1)) := by decide +kernel

theorem coupled_nonresonance {b q r s : ℕ}
    (hb : 6≤b) (hq : 0<q) (hq111 : q≤111)
    (hr : 0<r) (hr5 : r≤5) (hs : 0<s) (hs175 : s≤175)
    (hdiv : 3^r ∣ 2^s-1) :
    ¬Nat.ModEq (3^(b+5)) (coupledLeft b q r s) (coupledRight b q r s) := by
  let qi : Fin 111 := ⟨q-1,by omega⟩
  let ri : Fin 5 := ⟨r-1,by omega⟩
  let si : Fin 175 := ⟨s-1,by omega⟩
  have hqi : qi.val+1=q := by dsimp [qi];omega
  have hri : ri.val+1=r := by dsimp [ri];omega
  have hsi : si.val+1=s := by dsimp [si];omega
  have hg := core_ten_guard si ri (by simpa only [hri,hsi] using hdiv) qi
  rw [hqi,hri,hsi] at hg
  intro heq
  by_cases hb10 : 10≤b
  · have hd : (3:ℕ)^10 ∣ (3:ℕ)^(b+5) := pow_dvd_pow 3 (by omega)
    have hleft : (3:ℕ)^10 ∣ coupledLeft b q r s :=
      dvd_mul_of_dvd_right (pow_dvd_pow 3 hb10) _
    have hright : (3:ℕ)^10 ∣ 2^(b+1)*coupledCore q r s := by
      simpa only [coupledRight,coupledCore] using (heq.dvd_iff hd).mp hleft
    have hcop : Nat.Coprime ((3:ℕ)^10) (2^(b+1)) :=
      Nat.Coprime.pow 10 (b+1) (by decide : Nat.Coprime 3 2)
    exact hg (hcop.dvd_of_dvd_mul_left hright)
  · let i : Fin 4 := ⟨b-6,by omega⟩
    have hi : i.val+6=b := by dsimp [i];omega
    have hi5 : i.val+11=b+5 := by omega
    have hh := small_b_guard si ri (by simpa only [hri,hsi] using hdiv) qi i
    rw [hqi,hri,hsi,hi,hi5] at hh
    exact hh heq

end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations


/-! Frozen arithmetic component: TerminalCoupledConstraints.lean
Original full-source SHA-256: 7ad5bb781999b9f48baa07b1475c09520501aa1c6de772a5ebc32c207a3702ce
Local imports and constructor-only consumers are omitted. -/

/-!
The actual forward second-exit identity and one genuine terminal incoming
divisibility condition force a small terminal odd exponent and a divisor
of 2^s-1. Only the exponent-only terminal_six_guard is consumed; no
source, trajectory, convergence or nonmerger premise is introduced.
-/

namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations

/-- Cancel the dyadic denominator in the forward second-exit identity. -/
theorem forward_exit_three_pow_dvd {a b u y k : ℕ} (hk : k≤b)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1)) :
    3^k ∣ y+1 := by
  have hd : (3:ℕ)^k ∣ 3^b*(3^a*u+1) :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 hk) _
  rw [←hforward] at hd
  have hcop : Nat.Coprime ((3:ℕ)^k) (2^(b+1)) :=
    Nat.Coprime.pow k (b+1) (by decide : Nat.Coprime 3 2)
  exact hcop.dvd_of_dvd_mul_left hd

/-- Subtract the two endpoint expressions using an exact positive-side
identity, so no truncated-subtraction premise is needed. -/
theorem terminal_shift_divisor {y s k : ℕ}
    (hy : 3^k ∣ y+1) (hinner : 3^k ∣ 2^s*y+1) :
    3^k ∣ 2^s-1 := by
  have hs : 1≤(2:ℕ)^s := by
    have hp : 0<(2:ℕ)^s := Nat.pow_pos (by decide)
    omega
  have hshift : 2^s*y+1+(2^s-1)=2^s*(y+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hd : (3:ℕ)^k ∣ 2^s*(y+1) := dvd_mul_of_dvd_right hy _
  rw [←hshift] at hd
  exact (Nat.dvd_add_iff_right hinner).mpr hd

/-- For a positive terminal even length at most175 and a forward second
run of length at least6, every integral terminal incoming block has
odd exponent at most5 and divides the corresponding dyadic difference. -/
theorem terminal_coupled_constraints {a b r s u y : ℕ}
    (hb : 6≤b) (hs : 0<s) (hs175 : s≤175)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hinner : 3^r ∣ 2^s*y+1) :
    r≤5 ∧ 3^r ∣ 2^s-1 := by
  have hr5 : r≤5 := by
    by_contra hn
    have hr6 : 6≤r := by omega
    have hy6 : (3:ℕ)^6 ∣ y+1 := forward_exit_three_pow_dvd hb hforward
    have hi6 : (3:ℕ)^6 ∣ 2^s*y+1 :=
      (pow_dvd_pow 3 hr6).trans hinner
    have hd6 := terminal_shift_divisor hy6 hi6
    have hguard := terminal_six_guard ⟨s-1,by omega⟩
    change ¬(3:ℕ)^6 ∣ 2^(s-1+1)-1 at hguard
    rw [Nat.sub_add_cancel (by omega : 1≤s)] at hguard
    exact hguard hd6
  exact ⟨hr5,terminal_shift_divisor
    (forward_exit_three_pow_dvd (by omega : r≤b) hforward) hinner⟩


end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations


/-! Frozen arithmetic component: TwoRunOddBudget.lean
Original full-source SHA-256: a43d125ae6ba114cb97761d3030a415d0c64f4b01bbb301655d70c77dd03b40c
Local imports and constructor-only consumers are omitted. -/

/-!
An incoming odd-budget obstruction for C5's exact two-run master equation.
The arithmetic comparison needs no finite-verification or no-merger premise.
The final consumer uses C9's unchanged, genuinely integral visitor.
Original C5 normalization and C9 constructor authors retain their credit.
-/
namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations

set_option autoImplicit false

theorem twice_two_pow_le_three_pow {d : ℕ} (hd : 2 ≤ d) :
    2 ^ (d + 1) ≤ 3 ^ d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
  calc
    2 ^ (2 + j + 1) = 8 * 2 ^ j := by
      rw [show 2+j+1=3+j by omega, pow_add]
      norm_num
    _ ≤ 9 * 3 ^ j := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ (2 + j) := by rw [pow_add]; norm_num

/-- Losing at least two odd inputs supplies the factor of two in the
forward master equation. -/
theorem odd_budget_power_comparison {a b P : ℕ} (hP : P + 2 ≤ a + b) :
    2 ^ (a + b + 1) * 3 ^ P ≤ 2 ^ P * 3 ^ (a + b) := by
  let d := a+b-P
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hA : a+b=P+d := by dsimp [d]; omega
  have hA' : a+b+1=P+(d+1) := by omega
  calc
    2 ^ (a+b+1) * 3 ^ P = (2 ^ P * 3 ^ P) * 2 ^ (d+1) := by
      rw [hA', pow_add]
      ring
    _ ≤ (2 ^ P * 3 ^ P) * 3 ^ d :=
      Nat.mul_le_mul_left _ (twice_two_pow_le_three_pow hd)
    _ = 2 ^ P * 3 ^ (a+b) := by rw [hA, pow_add]; ring

/-- Pure Nat comparison: the incoming shifted lower bound and the exact
forward master equation rule out a smaller visitor with this odd budget.
The cofactor may be zero in this arithmetic lemma; actual sources have u>0. -/
theorem le_of_two_run_master_odd_budget {a b P u n y z : ℕ}
    (hshape : n+1=2^a*u)
    (hmaster : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hvisitor : 2^P*(y+1)≤3^P*(z+1))
    (hP : P+2≤a+b) : n≤z := by
  have hcoeff := odd_budget_power_comparison hP
  have hbound : (2^(b+1)*3^P)*(n+1) ≤ (2^(b+1)*3^P)*(z+1) := by
    calc
      (2^(b+1)*3^P)*(n+1) = (2^(a+b+1)*3^P)*u := by
        rw [hshape, show a+b+1=a+(b+1) by omega, pow_add]
        ring
      _ ≤ (2^P*3^(a+b))*u := Nat.mul_le_mul_right u hcoeff
      _ = 2^P*(3^b*(3^a*u)) := by rw [pow_add]; ring
      _ ≤ 2^P*(3^b*(3^a*u+1)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ = 2^P*(2^(b+1)*(y+1)) := by rw [hmaster]
      _ = 2^(b+1)*(2^P*(y+1)) := by ring
      _ ≤ 2^(b+1)*(3^P*(z+1)) := Nat.mul_le_mul_left _ hvisitor
      _ = (2^(b+1)*3^P)*(z+1) := by ring
  have hpos : 0 < 2^(b+1)*3^P := by positivity
  have hle : n+1≤z+1 := Nat.le_of_mul_le_mul_left hbound hpos
  omega


end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations


/-! Frozen arithmetic component: ZeroConstantSize.lean
Original full-source SHA-256: cca8d42e278cec89c3c568e587a25d193b2a37fe5727414c33c88ff40e972b18
Local imports and constructor-only consumers are omitted. -/

/-! Size of an exact zero-constant resonance. This pure arithmetic
consumer keeps the cofactor's ternary-unit hypothesis explicit. It has
no orbit, height cutoff, constructor, or convergence dependency. -/
namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations

/-- At zero coupled constant, a positive intermediate even length cannot
produce a source below the original one. The final even length may be0.
No positivity assumption on the two odd lengths is needed here. -/
theorem zero_constant_source_le {a b p q r s u n z : ℕ}
    (hshape : n+1=2^a*u) (hu : ¬3∣u) (hq : 0<q)
    (hbalance : 2^(b+1)*3^(p+r)*(z+1)=
      2^(p+q+r+s)*3^(a+b)*u) : n≤z := by
  have hP : p+r≤a+b := by
    by_contra hbad
    have hdiv : (3:ℕ)^(a+b+1) ∣ 2^(b+1)*3^(p+r)*(z+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow 3 (by omega : a+b+1≤p+r)) _) _
    rw [hbalance] at hdiv
    have hd : (3:ℕ)^(a+b+1) ∣
        3^(a+b)*(2^(p+q+r+s)*u) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hdiv
    rw [pow_succ] at hd
    have hd3 : (3:ℕ) ∣ 2^(p+q+r+s)*u :=
      Nat.dvd_of_mul_dvd_mul_left
        (Nat.pow_pos (by decide : 0<(3:ℕ))) hd
    have hcop : Nat.Coprime 3 (2^(p+q+r+s)) :=
      (by decide : Nat.Coprime 3 2).pow_right _
    exact hu (hcop.dvd_of_dvd_mul_left hd3)
  let d : ℕ := a+b-(p+r)
  have hA : a+b=(p+r)+d := by dsimp [d];omega
  have hS : p+q+r+s=(p+r)+(q+s) := by omega
  have hred : 2^(b+1)*(z+1)=2^(p+q+r+s)*3^d*u := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.pow_pos (by decide : 0<(3:ℕ)) : 0<3^(p+r))
    calc
      3^(p+r)*(2^(b+1)*(z+1)) =
          2^(b+1)*3^(p+r)*(z+1) := by ring
      _ = 2^(p+q+r+s)*3^(a+b)*u := hbalance
      _ = 3^(p+r)*(2^(p+q+r+s)*3^d*u) := by
        rw [hA,pow_add]
        ring
  have hQ : 2≤(2:ℕ)^(q+s) :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤q+s)
  have hpow : (2:ℕ)^d≤3^d := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) d
  have hcore : (2:ℕ)^(d+1)≤2^(q+s)*3^d := by
    calc
      2^(d+1)=2*2^d := by rw [pow_succ];ring
      _ ≤ 2^(q+s)*3^d := Nat.mul_le_mul hQ hpow
  have hscaled : 2^(a+b+1)*u≤2^(p+q+r+s)*3^d*u := by
    calc
      2^(a+b+1)*u=2^(p+r)*2^(d+1)*u := by
        rw [hA,Nat.add_assoc,pow_add]
      _ ≤ 2^(p+r)*(2^(q+s)*3^d)*u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcore)
      _ = 2^(p+q+r+s)*3^d*u := by
        rw [hS,pow_add]
        ring
  have hnscale : 2^(b+1)*(n+1)≤2^(b+1)*(z+1) := by
    calc
      2^(b+1)*(n+1)=2^(a+b+1)*u := by
        rw [hshape]
        simp only [pow_add]
        ring
      _ ≤ 2^(p+q+r+s)*3^d*u := hscaled
      _ = 2^(b+1)*(z+1) := hred.symm
  have hle : n+1≤z+1 := Nat.le_of_mul_le_mul_left hnscale
    (Nat.pow_pos (by decide : 0<(2:ℕ)))
  omega

end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations


/-! Frozen arithmetic component: ZeroTerminalObstruction.lean
Original full-source SHA-256: bda8c90c512b1f623b11aec7eb2ba7f080a72724930ec8f72e47d1ad23d4482c
Local imports and constructor-only consumers are omitted. -/

/-!
The zero-terminal-halving subcase of C9's incoming two-block constructor.
Only block-length parameters are checked finitely. The forward source,
cofactor and incoming visitor remain symbolic. C5/C9 authors retain credit.
-/
namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-- In this length range, a nonzero halving block has fewer than five
ternary digits of cancellation. This certificate enumerates lengths only. -/
theorem zero_terminal_q_guard : ∀ q : Fin 111,
    ¬(3:ℕ)^5 ∣ 2^(q.val+1)-1 := by decide +kernel

/-- The reduced zero-terminal resonance has only these two exceptional
length pairs in the bounded inner-deficit range. -/
theorem zero_terminal_small_guard : ∀ q : Fin 111, ∀ j : Fin 5,
    Nat.ModEq ((3:ℕ)^(j.val+5))
      (2^(q.val+1)*3^j.val)
      (2^(j.val+1)*(2^(q.val+1)-1)) →
    (q.val+1=1 ∧ j.val=0) ∨ (q.val+1=2 ∧ j.val=1) := by decide +kernel

/-- Elementary exact valuation bound, without multiplicity machinery. -/
theorem three_pow_dvd_unit_mul_le {e d u : ℕ}
    (hu : ¬3∣u) (hd : 3^e∣3^d*u) : e≤d := by
  by_contra h
  have hde : d+1≤e := by omega
  have hh : 3^(d+1)∣3^d*u := (pow_dvd_pow 3 hde).trans hd
  rw [pow_succ] at hh
  exact hu (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(3:ℕ)^d) hh)

theorem three_not_dvd_pow_mul_add_one {a u : ℕ} (ha : 0<a) :
    ¬3∣3^a*u+1 := by
  have hm : 3∣3^a*u := dvd_mul_of_dvd_left
    (by simpa only [pow_one] using (pow_dvd_pow 3 ha)) u
  rintro ⟨v,hv⟩
  obtain ⟨w,hw⟩ := hm
  omega

/-- Integrality of the terminal s=0 block bounds its odd length by b. -/
theorem zero_terminal_inner_le {a b r u y : ℕ} (ha : 0<a)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hinner : 3^r∣y+1) : r≤b := by
  have hm : 3^r∣3^b*(3^a*u+1) := by
    rw [←hforward]
    exact dvd_mul_of_dvd_right hinner _
  exact three_pow_dvd_unit_mul_le (three_not_dvd_pow_mul_add_one ha) hm

/-- Cancel the common exact ternary and binary powers from the genuine
forward/incoming resonance. -/
theorem zero_terminal_reduced_resonance {b q r : ℕ} (hrb : r≤b)
    (hres : Nat.ModEq (3^(b+5)) (coupledLeft b q r 0) (coupledRight b q r 0)) :
    Nat.ModEq (3^(b-r+5)) (2^q*3^(b-r))
      (2^(b-r+1)*(2^q-1)) := by
  let j := b-r
  have hb : b=r+j := by dsimp [j];omega
  have hL : coupledLeft b q r 0=3^r*(2^r*(2^q*3^j)) := by
    unfold coupledLeft
    rw [hb]
    simp only [Nat.add_zero,pow_add]
    ring
  have hR : coupledRight b q r 0=3^r*(2^r*(2^(j+1)*(2^q-1))) := by
    unfold coupledRight
    rw [hb]
    simp only [pow_zero,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    rw [show r+j+1=r+(j+1) by omega,pow_add]
    ring
  have hmod : b+5=r+(j+5) := by omega
  rw [hL,hR,hmod,pow_add] at hres
  have hc := Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^r≠0) hres
  have hcop : Nat.Coprime ((3:ℕ)^(j+5)) (2^r) :=
    Nat.Coprime.pow (j+5) r (by decide : Nat.Coprime 3 2)
  exact Nat.ModEq.cancel_left_of_coprime hcop hc

/-- All symbolic b,r are reduced either by a five-digit valuation argument
or by the small length certificate; no starts are enumerated. -/
theorem zero_terminal_resonance_classification {b q r : ℕ}
    (hq : 0<q) (hqB : q≤111) (hrb : r≤b)
    (hres : Nat.ModEq (3^(b+5)) (coupledLeft b q r 0) (coupledRight b q r 0)) :
    (q=1 ∧ b=r) ∨ (q=2 ∧ b=r+1) := by
  have hc := zero_terminal_reduced_resonance hrb hres
  have hqfin : q-1<111 := by omega
  have hguard : ¬(3:ℕ)^5∣2^q-1 := by
    simpa only [Nat.sub_add_cancel hq] using zero_terminal_q_guard ⟨q-1,hqfin⟩
  have hj : b-r<5 := by
    by_contra h
    have h5 : 5≤b-r := by omega
    have hdivL : (3:ℕ)^5∣2^q*3^(b-r) :=
      dvd_mul_of_dvd_right (pow_dvd_pow 3 h5) _
    have hdivR : (3:ℕ)^5∣2^(b-r+1)*(2^q-1) :=
      (hc.dvd_iff (pow_dvd_pow 3 (by omega : 5≤b-r+5))).mp hdivL
    have hcop : Nat.Coprime ((3:ℕ)^5) (2^(b-r+1)) :=
      Nat.Coprime.pow 5 (b-r+1) (by decide : Nat.Coprime 3 2)
    exact hguard (hcop.dvd_of_dvd_mul_left hdivR)
  have hs := zero_terminal_small_guard ⟨q-1,hqfin⟩ ⟨b-r,hj⟩
  simp only [Nat.sub_add_cancel hq] at hs
  rcases hs hc with h|h
  · exact Or.inl ⟨h.1,by omega⟩
  · exact Or.inr ⟨h.1,by omega⟩

theorem zero_terminal_classification_constant_eq {b q r : ℕ}
    (h : (q=1 ∧ b=r) ∨ (q=2 ∧ b=r+1)) :
    coupledLeft b q r 0=coupledRight b q r 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold coupledLeft coupledRight
    simp only [Nat.add_zero,pow_zero,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    norm_num
    omega
  · unfold coupledLeft coupledRight
    simp only [Nat.add_zero,pow_zero,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    simp only [pow_add]
    norm_num
    ring

/-- A zero coupled constant restores a direct source-size obstruction.
The cofactor unit condition is essential and stays explicit. -/
theorem le_of_zero_coupled_constant {a b p q r s u n y z : ℕ}
    (hshape : n+1=2^a*u) (hunit : ¬3∣u) (hq : 0<q)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hincoming : 3^(p+r)*(z+1)+2^p*3^r*(2^q-1)=
      2^(p+q+r)*(2^s*y+1))
    (hzero : coupledLeft b q r s=coupledRight b q r s) : n≤z := by
  have hb := coupled_exit_balance hforward hincoming
  rw [hzero] at hb
  have hbal : 2^(b+1)*3^(p+r)*(z+1)=2^(p+q+r+s)*3^(a+b)*u := by omega
  exact zero_constant_source_le hshape hunit hq hbal


end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations

namespace CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations

/-! Direct clients of explicit integer block endpoint equations. These
equations are identities supplied by genuine integral block transports,
not unresolved convergence or smaller-visitor hypotheses. -/

theorem equation_inner_divisor {r s y w : ℕ}
    (hinner : 3^r*(w+1)=2^r*(2^s*y+1)) :
    3^r ∣ 2^s*y+1 := by
  have hd : (3:ℕ)^r ∣ 2^r*(2^s*y+1) := by
    rw [←hinner]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime ((3:ℕ)^r) (2^r) :=
    Nat.Coprime.pow r r (by decide : Nat.Coprime 3 2)
  exact hcop.dvd_of_dvd_mul_left hd

theorem equation_incoming_balance {p q r s y w z : ℕ}
    (hinner : 3^r*(w+1)=2^r*(2^s*y+1))
    (houter : 3^p*(z+1)=2^p*(2^q*w+1)) :
    3^(p+r)*(z+1)+2^p*3^r*(2^q-1)=
      2^(p+q+r)*(2^s*y+1) := by
  have hqpow : 1≤(2:ℕ)^q := by
    have hh : 0<(2:ℕ)^q := Nat.pow_pos (by decide)
    omega
  have hbin : 2^q*w+1+(2^q-1)=2^q*(w+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  calc
    _ = 3^r*(3^p*(z+1))+2^p*3^r*(2^q-1) := by rw [pow_add];ring
    _ = 3^r*(2^p*(2^q*w+1))+2^p*3^r*(2^q-1) := by rw [houter]
    _ = 2^p*3^r*(2^q*w+1+(2^q-1)) := by ring
    _ = 2^p*3^r*(2^q*(w+1)) := by rw [hbin]
    _ = 2^(p+q)*(3^r*(w+1)) := by rw [pow_add];ring
    _ = 2^(p+q)*(2^r*(2^s*y+1)) := by rw [hinner]
    _ = _ := by rw [pow_add];ring

theorem equation_incoming_shifted_lower {p q r s y w z : ℕ}
    (hinner : 3^r*(w+1)=2^r*(2^s*y+1))
    (houter : 3^p*(z+1)=2^p*(2^q*w+1)) :
    2^(p+r)*(y+1)≤3^(p+r)*(z+1) := by
  have hy : y≤2^s*y := Nat.le_mul_of_pos_left y (Nat.pow_pos (by decide))
  have hw : w≤2^q*w := Nat.le_mul_of_pos_left w (Nat.pow_pos (by decide))
  have hi : 2^r*(y+1)≤3^r*(w+1) := by
    calc
      _ ≤ 2^r*(2^s*y+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := hinner.symm
  have ho : 2^p*(w+1)≤3^p*(z+1) := by
    calc
      _ ≤ 2^p*(2^q*w+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := houter.symm
  calc
    _ = 2^p*(2^r*(y+1)) := by rw [pow_add];ring
    _ ≤ 2^p*(3^r*(w+1)) := Nat.mul_le_mul_left _ hi
    _ = 3^r*(2^p*(w+1)) := by ring
    _ ≤ 3^r*(3^p*(z+1)) := Nat.mul_le_mul_left _ ho
    _ = _ := by rw [pow_add];ring

theorem equation_positive_terminal_budget {a b u y w z p q r s : ℕ}
    (ha : 5≤a) (hb : 6≤b) (hq : 0<q) (hr : 0<r)
    (hq111 : q≤111) (hs : 0<s) (hs175 : s≤175)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hinner : 3^r*(w+1)=2^r*(2^s*y+1))
    (houter : 3^p*(z+1)=2^p*(2^q*w+1)) : p+r≤b+4 := by
  have hd := equation_inner_divisor hinner
  obtain ⟨hr5,hdiv⟩ := terminal_coupled_constraints hb hs hs175 hforward hd
  by_contra hn
  have hP : b+5≤p+r := by omega
  have hres := coupled_exit_bplus5_modEq hP (by omega : b+5≤a+b)
    hforward (equation_incoming_balance hinner houter)
  exact (coupled_nonresonance hb hq hq111 hr hr5 hs hs175 hdiv) hres

/-- Standalone positive-terminal obstruction. No ternary-unit premise
is needed in this subcase. -/
theorem native_positive_terminal_not_smaller {a b u n y w z p q r s : ℕ}
    (ha : 6≤a) (hb : 6≤b) (hshape : n+1=2^a*u)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hq : 0<q) (hr : 0<r) (hq111 : q≤111)
    (hs : 0<s) (hs175 : s≤175)
    (hinner : 3^r*(w+1)=2^r*(2^s*y+1))
    (houter : 3^p*(z+1)=2^p*(2^q*w+1)) : n≤z := by
  have hP := equation_positive_terminal_budget (by omega : 5≤a) hb hq hr
    hq111 hs hs175 hforward hinner houter
  exact le_of_two_run_master_odd_budget hshape hforward
    (equation_incoming_shifted_lower hinner houter) (by omega)

/-- Standalone zero-terminal boundary, including both exceptional
zero-constant resonances. The source cofactor remains a three-unit. -/
theorem native_zero_terminal_not_smaller {a b u n y w z p q r : ℕ}
    (ha : 6≤a) (hunit : ¬3∣u) (hshape : n+1=2^a*u)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (hq : 0<q) (hq111 : q≤111)
    (hinner : 3^r*(w+1)=2^r*(2^0*y+1))
    (houter : 3^p*(z+1)=2^p*(2^q*w+1)) : n≤z := by
  have hincoming := equation_incoming_balance hinner houter
  have hvisitor := equation_incoming_shifted_lower hinner houter
  by_contra hn
  have hsmall : z<n := by omega
  have hP : a+b≤p+r+1 := by
    by_contra hnP
    have hle := le_of_two_run_master_odd_budget hshape hforward hvisitor
      (by omega : p+r+2≤a+b)
    omega
  have hres := coupled_exit_bplus5_modEq (by omega : b+5≤p+r)
    (by omega : b+5≤a+b) hforward hincoming
  have hrb := zero_terminal_inner_le (by omega : 0<a) hforward
    (by simpa only [pow_zero,Nat.one_mul] using equation_inner_divisor hinner)
  have hzero := zero_terminal_classification_constant_eq
    (zero_terminal_resonance_classification hq hq111 hrb hres)
  exact (Nat.not_le_of_gt hsmall)
    (le_of_zero_coupled_constant hshape hunit hq hforward hincoming hzero)

/-- Genuine explicit integral block equations never supply a smaller
source in this second-phase parameter region, including s=0. This is a
grammar obstruction, not a convergence or remaining-mergers theorem. -/
theorem native_second_phase_block_equations_not_smaller
    {a b u n y w z p q r s : ℕ}
    (ha : 6≤a) (hb : 6≤b) (hunit : ¬3∣u)
    (hshape : n+1=2^a*u)
    (hforward : 2^(b+1)*(y+1)=3^b*(3^a*u+1))
    (_hp : 0<p) (hq : 0<q) (hr : 0<r) (hq111 : q≤111) (hs175 : s≤175)
    (hinner : 3^r*(w+1)=2^r*(2^s*y+1))
    (houter : 3^p*(z+1)=2^p*(2^q*w+1)) : n≤z := by
  by_cases hs0 : s=0
  · subst s
    exact native_zero_terminal_not_smaller ha hunit hshape hforward hq hq111
      hinner houter
  · exact native_positive_terminal_not_smaller ha hb hshape hforward hq hr
      hq111 (by omega) hs175 hinner houter

#print axioms native_positive_terminal_not_smaller
#print axioms native_zero_terminal_not_smaller
#print axioms native_second_phase_block_equations_not_smaller

end CollatzConjecture.MixedDescent.NativeSecondPhaseBlockEquations
