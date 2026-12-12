import Collatz.Community.Ledger.SparsePhysicalTernary

/-!
# Signed parity shadows cannot supply short tails at a deep historical gate

A positive donor and a negative shadow of magnitude d have the same first
p parity choices exactly when their positive magnitudes sum to a multiple
of 2^p. At an actual sparse half-parent in the historical residual, a cheap
donor hitting the initial upper iterate after p shared steps and f further
steps requires B < 2^f (donor+d). If both magnitudes fit the original
wallet, at least 17 further steps are necessary, regardless of p and of
the order of the odd and even letters.
-/

namespace CollatzConjecture.SparseSignedDonorHorizon

open Function
open SparsePhysicalBinary (wallet parent)
open TriplingFullHorizonResidual (Residual4)

def negativeStep (d : ℕ) : ℕ := if Even d then d/2 else (3*d-1)/2

/-- The shortcut orbit of y and the signed shortcut orbit of -d have
identical parity choices through the first p steps. -/
def Shadow : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | p+1, y, d => (Even y ↔ Even d) ∧ Shadow p (shortcutStep y) (negativeStep d)

private theorem next_pos {d : ℕ} (dp : 0<d) : 0<negativeStep d := by
  unfold negativeStep
  split
  · rename_i ev;rw [Nat.even_iff] at ev;omega
  · omega

private theorem even_sum {y d : ℕ} (ye : Even y) (de : Even d) :
    2*(shortcutStep y+negativeStep d)=y+d := by
  rw [shortcutStep,if_pos ye,negativeStep,if_pos de]
  rw [Nat.even_iff] at ye de
  omega

private theorem odd_sum {y d : ℕ} (dp : 0<d) (yo : ¬Even y) (dn : ¬Even d) :
    2*(shortcutStep y+negativeStep d)=3*(y+d) := by
  rw [shortcutStep,if_neg yo,negativeStep,if_neg dn]
  rw [Nat.even_iff] at yo dn
  omega

theorem shadow_iff (p y d : ℕ) (dp : 0<d) : Shadow p y d ↔ 2^p∣y+d := by
  induction p generalizing y d with
  | zero => simp [Shadow]
  | succ p ih =>
    change ((Even y ↔ Even d) ∧ Shadow p (shortcutStep y) (negativeStep d)) ↔ _
    rw [ih _ _ (next_pos dp)]
    constructor
    · rintro ⟨par,v,eq⟩
      by_cases even : Even y
      · refine ⟨v,?_⟩
        calc y+d=2*(shortcutStep y+negativeStep d) := (even_sum even (par.mp even)).symm
          _ = 2^(p+1)*v := by rw [eq,pow_succ];ring
      · have times : 2^(p+1)∣3*(y+d) := by
          refine ⟨v,?_⟩
          rw [←odd_sum dp even (fun de => even (par.mpr de)),eq,pow_succ];ring
        exact ((by decide : Nat.Coprime 2 3).pow_left (p+1)).dvd_of_dvd_mul_left times
    · rintro ⟨v,eq⟩
      have fac : y+d=2*(2^p*v) := by rw [eq,pow_succ];ring
      have par : Even y ↔ Even d := by rw [Nat.even_iff,Nat.even_iff];omega
      refine ⟨par,?_⟩
      by_cases even : Even y
      · exact ⟨v,by have s:=even_sum even (par.mp even);omega⟩
      · have s := odd_sum dp even (fun de => even (par.mpr de))
        refine ⟨3*v,?_⟩
        have re : 3*(2^p*v)=2^p*(3*v) := by ring
        omega

private theorem scale {p f y d : ℕ} (dp : 0<d) (share : 2^p∣y+d) :
    2^(p+f)≤2^f*(y+d) := by
  have m := Nat.le_of_dvd (by omega : 0<y+d) share
  rw [pow_add,Nat.mul_comm (2^p) (2^f)]
  exact Nat.mul_le_mul_left _ m

/-- The two original entrance points differ by precisely one step of
slack. This form can be used directly with an affine donor formula. -/
theorem entrance_cost {L w k p f y d : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (resid : Residual4 (parent k)) (yp : 0<y) (paid : 196609*y≤parent k)
    (dp : 0<d) (share : 2^p∣y+d) :
    (shortcutStep^[p+f] y=8*wallet k-1 → parent k<2^(f+1)*(y+d)) ∧
    (shortcutStep^[p+f] y=12*wallet k-1 → parent k<2^f*(y+d)) := by
  have time := SparsePhysicalTernary.initial_upper_horizon deep wp row long resid yp paid (j:=p+f)
  have bp : parent k≠0 := by unfold parent;omega
  constructor
  · intro hit
    have bound := time.1 hit
    have pow : parent k<2^(p+(f+1)) := (Nat.log2_lt bp).mp (by omega)
    exact pow.trans_le (scale dp share)
  · intro hit
    have bound := time.2 hit
    have pow : parent k<2^(p+f) := (Nat.log2_lt bp).mp (by omega)
    exact pow.trans_le (scale dp share)

/-- A long signed cycle, or any other signed parity word, leaves a
mandatory positive tail when its starting magnitude is also affordable. -/
theorem required_tail {L w k p f y d : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (resid : Residual4 (parent k)) (yp : 0<y) (paid : 196609*y≤parent k)
    (dp : 0<d) (cheap : 196609*d≤parent k) (shadow : Shadow p y d) :
    (shortcutStep^[p+f] y=8*wallet k-1 → 16≤f) ∧
    (shortcutStep^[p+f] y=12*wallet k-1 → 17≤f) := by
  have costs := entrance_cost deep wp row long resid yp paid dp ((shadow_iff p y d dp).mp shadow) (f:=f)
  have small (i : ℕ) (lim : i ≤ 16) : 2^i*(y+d)≤parent k := by
    have power := Nat.pow_le_pow_right (by decide : 0<2) lim
    have rate := Nat.mul_le_mul_right (y+d) power
    change 2^i*(y+d)≤65536*(y+d) at rate
    omega
  constructor
  · intro hit
    by_contra! no
    exact (costs.1 hit).not_ge (small _ (by omega))
  · intro hit
    by_contra! no
    exact (costs.2 hit).not_ge (small _ (by omega))

/-- A fixed signed cycle eventually has a starting magnitude smaller than
half a wallet. In that regime each required tail gains another step. -/
theorem required_tail_half {L w k p f y d : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (resid : Residual4 (parent k)) (yp : 0<y) (paid : 196609*y≤parent k)
    (dp : 0<d) (cheap : 393218*d≤parent k) (share : 2^p∣y+d) :
    (shortcutStep^[p+f] y=8*wallet k-1 → 17≤f) ∧
    (shortcutStep^[p+f] y=12*wallet k-1 → 18≤f) := by
  have costs := entrance_cost deep wp row long resid yp paid dp share (f:=f)
  have small (i : ℕ) (lim : i ≤ 17) : 2^i*(y+d)≤parent k := by
    have power := Nat.pow_le_pow_right (by decide : 0<2) lim
    have rate := Nat.mul_le_mul_right (y+d) power
    change 2^i*(y+d)≤131072*(y+d) at rate
    omega
  constructor
  · intro hit
    by_contra! no
    exact (costs.1 hit).not_ge (small _ (by omega))
  · intro hit
    by_contra! no
    exact (costs.2 hit).not_ge (small _ (by omega))

#print axioms shadow_iff
#print axioms entrance_cost
#print axioms required_tail
#print axioms required_tail_half

end CollatzConjecture.SparseSignedDonorHorizon
