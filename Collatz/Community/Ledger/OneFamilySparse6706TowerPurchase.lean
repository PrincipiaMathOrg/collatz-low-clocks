import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.Row314AffineWordReplay

/-! An ordinary meeting on the phase-seven progression of original Sparse
registration 6706.  Every height at least two is allowed. -/
namespace CollatzConjecture.OneFamilySparse6706TowerPurchase

open Function

abbrev buyer (k : ℕ) := 98538490 + 382205952*k

/-- At 21 ticks both heads are on the same tower scale. -/
theorem prefixes (u : ℕ) :
    shortcutStep^[21] (buyer (3+4*u)) = 2839824791+3486784401*u ∧
    shortcutStep^[21] (9*buyer (3+4*u)-1) = 315536087+387420489*u := by
  have lo : buyer (3+4*u) = 1245156346+1528823808*u := by unfold buyer; omega
  have hi : 9*buyer (3+4*u)-1 = 11206407113+13759414272*u := by unfold buyer; omega
  constructor
  · rw [lo]
    exact Row314AffineWordReplay.sound 21 1245156346 1528823808 2839824791 3486784401 (by decide +kernel) u
  · rw [hi]
    exact Row314AffineWordReplay.sound 21 11206407113 13759414272 315536087 387420489 (by decide +kernel) u

private theorem last_eight (v : ℕ) :
    shortcutStep^[8] (1664+2304*v) = shortcutStep^[8] (184+256*v) := by
  exact (Row314AffineWordReplay.sound 8 1664 2304 20 27 (by decide +kernel) v).trans
    (Row314AffineWordReplay.sound 8 184 256 20 27 (by decide +kernel) v).symm

private theorem reindex (k v : ℕ) (eqn : 99882885+387420489*k=4*v) :
    ∃ u : ℕ, k=3+4*u ∧ v=315536088+387420489*u := by
  have mod4 : (99882885+387420489*k)%4=0 := by rw [eqn]; simp
  rw [Nat.add_mod, Nat.mul_mod] at mod4
  norm_num at mod4
  have rem : k%4=3 := by clear eqn; omega
  have repr := Nat.mod_add_div k 4
  rw [rem] at repr
  refine ⟨k/4,repr.symm,?_⟩
  nth_rw 1 [←repr] at eqn
  omega

private theorem endpoints (d k q : ℕ) (index : 99882885+387420489*k=2^(d+2)*q) :
    shortcutStep^[21] (buyer k) = 2^d*(9*q)-1 ∧
    shortcutStep^[21] (9*buyer k-1) = 2^d*q-1 := by
  have split : 2^(d+2)*q=4*(2^d*q) := by ring
  obtain ⟨u,rfl,v⟩ := reindex k (2^d*q) (index.trans split)
  obtain ⟨lo,up⟩ := prefixes u
  have reorder : 2^d*(9*q) = 9*(2^d*q) := by ring
  rw [lo,up,reorder,v]
  omega

private theorem at_phase (v : ℕ) (phase : v%256=185) :
    shortcutStep^[8] (9*v-1)=shortcutStep^[8] (v-1) := by
  have rep := Nat.mod_add_div v 256
  rw [phase] at rep
  have lo : 9*v-1=1664+2304*(v/256) := by omega
  have up : v-1=184+256*(v/256) := by omega
  rw [lo,up]
  exact last_eight (v/256)

private theorem after_two (d k q : ℕ)
    (index : 99882885+387420489*k = 2^(d+2)*q)
    (phase : (3^d*q)%256 = 185) :
    shortcutStep^[d+29] (buyer k) = shortcutStep^[d+29] (9*buyer k-1) := by
  have qpos : 0<q := by
    by_contra! hz
    have ez : q=0 := by omega
    simp [ez] at index
  obtain ⟨lo,up⟩ := endpoints d k q index
  have after_lo := adaptive_odd_shift d (9*q) (Nat.mul_pos (by decide) qpos)
  have after_up := adaptive_odd_shift d q qpos
  rw [show d+29=8+(d+21) by omega]
  simp only [Function.iterate_add_apply]
  rw [lo,up,after_lo,after_up,show 3^d*(9*q)=9*(3^d*q) by ring]
  exact at_phase _ phase

/-- Both physical buyer heads meet at the same stated clock. -/
theorem meeting (h k q : ℕ) (height : 2≤h)
    (index : 99882885+3^18*k = 2^h*q)
    (phase : (3^(h-2)*q)%256 = 185) :
    shortcutStep^[h+27] (buyer k) = shortcutStep^[h+27] (9*buyer k-1) := by
  have he : h-2+2=h := by omega
  have idx : 99882885+387420489*k=2^(h-2+2)*q := by
    rw [he]
    exact index
  have hit := after_two (h-2) k q idx phase
  simpa only [show h-2+29=h+27 by omega] using hit

/-- The original comparison uses ordinary invariance alone. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h k q : ℕ) (height : 2≤h)
    (index : 99882885+3^18*k=2^h*q)
    (phase : (3^(h-2)*q)%256=185) :
    TriplingOneFamilySparseRequests.Q P (buyer k) := by
  have labels : ∀ j x, P x ↔ P (shortcutStep^[j] x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply]
      exact (inv x).trans (ih _)
  have paid := meeting h k q height index phase
  have left := labels (h+27) (buyer k)
  have right := labels (h+27) (9*buyer k-1)
  rw [paid] at left
  exact left.trans right.symm

#print axioms prefixes
#print axioms meeting
#print axioms original
end CollatzConjecture.OneFamilySparse6706TowerPurchase
