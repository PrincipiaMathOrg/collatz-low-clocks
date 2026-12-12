import Collatz.Community.Ledger.OriginalSparseTowerZero
import Collatz.Community.Ledger.TowerJumpIsCollatz
import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Ledger.TriplingSignedThreeBasin

/-! The exact gap-three tower comparison from findings n-bc9f324e35,
using the shared tower coordinates and the original comparison. -/
namespace CollatzConjecture.Profile214GapThreeTower

open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open OriginalSparseTowerZero (node comparison)
open TowerJumpIsCollatz (ss_even ss_odd)

abbrev parent (k : ℕ) : ℕ := 10+144*k

private theorem extend {i j x y z : ℕ} (l : shortcutStep^[i] x=y)
    (r : shortcutStep^[j] y=z) : shortcutStep^[i+j] x=z := by
  rw [Nat.add_comm i j,iterate_add_apply,l,r]

theorem parent_four (k : ℕ) : shortcutStep^[4] (parent k)=2+27*k := by
  have s₁ : shortcutStep (parent k)=5+72*k := by dsimp [parent]; rw [ss_even _ (by omega)]; omega
  have s₂ : shortcutStep (5+72*k)=8+108*k := by rw [ss_odd _ (by omega)]; omega
  have s₃ : shortcutStep (8+108*k)=4+54*k := by rw [ss_even _ (by omega)]; omega
  have s₄ : shortcutStep (4+54*k)=2+27*k := by rw [ss_even _ (by omega)]; omega
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (parent k))))=_
  rw [s₁,s₂,s₃,s₄]

private theorem upper_three (k : ℕ) : shortcutStep^[3] (9*parent k-1)=101+1458*k := by
  have s₁ : shortcutStep (9*parent k-1)=134+1944*k := by
    dsimp [parent]; rw [ss_odd _ (by omega)]; omega
  have s₂ : shortcutStep (134+1944*k)=67+972*k := by rw [ss_even _ (by omega)]; omega
  have s₃ : shortcutStep (67+972*k)=101+1458*k := by rw [ss_odd _ (by omega)]; omega
  change shortcutStep (shortcutStep (shortcutStep (9*parent k-1)))=_
  rw [s₁,s₂,s₃]

/-- Both ordinary arms reach the same tower column with grades differing by three. -/
theorem exits {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) :
    shortcutStep^[13+h] (parent k)=node (h+8) w ∧
      shortcutStep^[13+h] (9*parent k-1)=node (h+5) w := by
  have wpos : 0<w := by by_contra! bad; simp [show w=0 by omega] at phase
  have L : shortcutStep (2+27*k)=2^(h+8)*w-1 := by
    have phase' := phase
    rw [show h+9=(h+8)+1 by omega,pow_succ,show 2^(h+8)*2*w=2*(2^(h+8)*w) by ring] at phase'
    rw [ss_even _ (by omega)]
    omega
  have first := extend (j:=1) (parent_four k) L
  have lo := extend first (AdjacentMergeRow18717.odd_run (h+8) w wpos)
  have U : 101+1458*k=2^10*(2^h*(27*w))-115 := by
    have pow : 2^(h+9)*w=512*(2^h*w) := by rw [pow_add]; norm_num; ring
    rw [pow] at phase
    have form : (2:ℕ)^10*(2^h*(27*w))=27648*(2^h*w) := by norm_num; ring
    rw [form]
    omega
  have positive : 115<2^10*(2^h*(27*w)) := by
    have enough : 0<2^h*(27*w) := by positivity
    norm_num
    omega
  have cert : TriplingSignedClock 115 1 10 2 := by decide +kernel
  have mid := triplingSignedClock_replay cert positive
  rw [←U,show 3^2*(2^h*(27*w))=2^h*(3^5*w) by ring] at mid
  have next := extend (upper_three k) mid
  have hi := extend next (AdjacentMergeRow18717.odd_run h (3^5*w) (by positivity))
  change shortcutStep^[13+h] (parent k)=3^(h+8)*w-1 ∧
    shortcutStep^[13+h] (9*parent k-1)=3^(h+5)*w-1
  refine ⟨?_,?_⟩
  · simpa only [show 4+1+(h+8)=13+h by omega] using lo
  · simpa only [show 3+10+h=13+h by omega,pow_add,Nat.mul_assoc] using hi

/-- Use the same `Below`; the comparison itself is this exact tower pair. -/
theorem comparison_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) :
    Q P (parent k) ↔ comparison P (h+8) w (node (h+5) w) := by
  obtain ⟨lo,hi⟩ := exits phase
  have l := label_iterate hp (13+h) (parent k)
  have r := label_iterate hp (13+h) (9*parent k-1)
  rw [lo] at l
  rw [hi] at r
  change (P (parent k)↔P (9*parent k-1)) ↔ (P (node (h+8) w)↔P (node (h+5) w))
  exact ⟨fun eq => l.symm.trans (eq.trans r),fun eq => l.trans (eq.trans r.symm)⟩

/-- Arbitrary binary valuation in the cofactor is absorbed by the same
ordinary odd run on both towers. This identifies the exact odd column. -/
theorem comparison_iff_odd_column {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) :
    ∃ d q, w=2^d*q ∧ q%2=1 ∧
      (Q P (parent k) ↔ comparison P (h+8+d) q (node (h+5+d) q)) := by
  have wpos : 0<w := by by_contra! bad; simp [show w=0 by omega] at phase
  obtain ⟨d,q,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd wpos.ne'
  have parity := Nat.odd_iff.mp odd
  have qpos : 0<q := by omega
  have step (g : ℕ) : shortcutStep^[d] (node g w)=node (g+d) q := by
    change shortcutStep^[d] (3^g*w-1)=3^(g+d)*q-1
    rw [eq,show 3^g*(2^d*q)=2^d*(3^g*q) by ring,
      AdjacentMergeRow18717.odd_run d (3^g*q) (by positivity),pow_add]
    ring
  have l := label_iterate hp d (node (h+8) w)
  have r := label_iterate hp d (node (h+5) w)
  rw [step] at l r
  exact ⟨d,q,eq,parity,(comparison_iff hp phase).trans
    ⟨fun h => l.symm.trans (h.trans r),fun h => l.trans (h.trans r.symm)⟩⟩

#print axioms parent_four
#print axioms exits
#print axioms comparison_iff
#print axioms comparison_iff_odd_column

end CollatzConjecture.Profile214GapThreeTower
