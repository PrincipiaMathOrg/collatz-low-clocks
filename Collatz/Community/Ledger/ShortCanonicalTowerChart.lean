import Collatz.Community.Ledger.CanonicalTowerMeetings

/-!
# A six-step entrance to variable-clock ordinary meetings on canonical towers

At every crest c=57+64a, six actual shortcut steps give the two
towers 27(a+1)-1 and 9(a+1)-1, the latter for both upper arms. Writing
a+1=2^n v and selecting one of the two odd cofactor phases gives the
exact first synchronized clock n+8.
-/
namespace CollatzConjecture.ShortCanonicalTowerChart

open Function
open TowerClockChart (Both FirstPair)
open TriplingProfile214ThickOriginalS (T odd_run_endpoint odd_run_survives worst_halvings)
open private crest_pair from Collatz.Community.Ledger.SparseRow6138Meeting

/-- The ordinary six-step head, on all three starts. -/
theorem entrance (a : ℕ) : let c:=57+64*a
    T^[6] (c-1)=27*(a+1)-1 ∧ T^[6] (3*c-1)=9*(a+1)-1 ∧
    T^[6] (9*c-1)=9*(a+1)-1 := by
  dsimp only
  have lo := shortcutIterate_add_pow 6 56 a
  have adj := shortcutIterate_add_pow 6 170 (3*a)
  have gap := shortcutIterate_add_pow 6 512 (9*a)
  have l : T^[6] 56=26 ∧ shortcutSlope 6 56=27 := by decide +kernel
  have j : T^[6] 170=8 ∧ shortcutSlope 6 170=3 := by decide +kernel
  have u : T^[6] 512=8 ∧ shortcutSlope 6 512=1 := by decide +kernel
  change T^[6] (56+64*a)=T^[6] 56+shortcutSlope 6 56*a at lo
  change T^[6] (170+64*(3*a))=T^[6] 170+shortcutSlope 6 170*(3*a) at adj
  change T^[6] (512+64*(9*a))=T^[6] 512+shortcutSlope 6 512*(9*a) at gap
  rw [l.1,l.2] at lo
  rw [j.1,j.2] at adj
  rw [u.1,u.2] at gap
  rw [show 57+64*a-1=56+64*a by omega,show 3*(57+64*a)-1=170+64*(3*a) by omega,
    show 9*(57+64*a)-1=512+64*(9*a) by omega,lo,adj,gap]
  omega

private theorem starts {c n v : ℕ} (vp : 0 < v) (eqn : c+7=2^(n+6)*v) :
    T^[6] (c-1)=2^n*(27*v)-1 ∧ T^[6] (3*c-1)=2^n*(9*v)-1 ∧
    T^[6] (9*c-1)=2^n*(9*v)-1 := by
  let a:=2^n*v-1
  have pow : 0 < 2^n*v := by positivity
  have ap : a+1=2^n*v := by dsimp [a];omega
  rw [pow_add (2:ℕ) n 6,show (2:ℕ)^6=64 by decide,
    show 2^n*64*v=64*(2^n*v) by ring] at eqn
  have form : 57+64*a=c := by omega
  have hs := entrance a
  dsimp only at hs
  rw [form,ap,show 27*(2^n*v)=2^n*(27*v) by ring,show 9*(2^n*v)=2^n*(9*v) by ring] at hs
  exact hs

/-- Any ordinary prefix reaching the two proportional odd towers has
the stated first meeting, independently of how the prefix was found. -/
theorem finish {x y p n a : ℕ} (ap : 0 < a)
    (lo : T^[p] x=2^n*(3*a)-1) (up : T^[p] y=2^n*a-1) (phase : 3^n*a%4=3) :
    FirstPair x y (n+p+2) ((3*(3^n*a)-1)/4) := by
  let d:=3^n*a
  have l : T^[n+p] x=3*d-1 := by
    rw [iterate_add_apply,lo,odd_run_endpoint n (3*a) (by positivity)]
    exact congrArg (·-1) (by dsimp [d];ring)
  have r : T^[n+p] y=d-1 := by rw [iterate_add_apply,up,odd_run_endpoint n a ap]
  have crest := crest_pair (c:=d) phase
  have before : T^[n+p+1] x ≠ T^[n+p+1] y := by
    rw [iterate_succ_apply' T (n+p) x,iterate_succ_apply' T (n+p) y,l,r]
    exact crest.1
  refine ⟨?_,?_,?_⟩
  · rw [Nat.add_comm (n+p) 2,iterate_add_apply,l,crest.2.1]
  · rw [Nat.add_comm (n+p) 2,iterate_add_apply,r,crest.2.2]
  · intro i lim eq
    apply before
    rw [show n+p+1=(n+p+1-i)+i by omega,iterate_add_apply,iterate_add_apply,eq]

private theorem complete {x y n v : ℕ} (vp : 0 < v) (lo : T^[6] x=2^n*(27*v)-1)
    (up : T^[6] y=2^n*(9*v)-1) (phase : 9*3^n*v%4=3) :
    FirstPair x y (n+8) ((27*3^n*v-1)/4) := by
  have e := finish (x:=x) (y:=y) (p:=6) (n:=n) (a:=9*v) (by positivity)
    (by rwa [show 3*(9*v)=27*v by ring]) up
    (by rwa [show 3^n*(9*v)=9*3^n*v by ring])
  simpa only [show 3*(3^n*(9*v))=27*3^n*v by ring] using e

/-- Both true canonical pairs attain the same first synchronized clock. -/
theorem direct {c n v : ℕ} (vp : 0 < v) (eqn : c+7=2^(n+6)*v) (phase : 9*3^n*v%4=3) :
    Both c (n+8) ((27*3^n*v-1)/4) := by
  obtain ⟨lo,adj,gap⟩ := starts vp eqn
  exact ⟨complete vp lo adj phase,complete vp lo gap phase⟩

/-- At the end of the odd run the two arms exchange roles on a new
canonical adjacent tower, even if its next two steps do not close. -/
theorem relay {c n v : ℕ} (vp : 0 < v) (eqn : c+7=2^(n+6)*v) :
    T^[n+6] (c-1)=3^(n+3)*v-1 ∧ T^[n+6] (3*c-1)=3^(n+2)*v-1 ∧
    T^[n+6] (9*c-1)=3^(n+2)*v-1 := by
  obtain ⟨lo,adj,gap⟩ := starts vp eqn
  simp only [iterate_add_apply,lo,adj,gap,odd_run_endpoint n (27*v) (by positivity),
    odd_run_endpoint n (9*v) (by positivity)]
  constructor
  · exact congrArg (·-1) (by ring)
  · constructor <;> exact congrArg (·-1) (by ring)

/-- The new binary price is (c+7)/64, independently of the odd-run
length. It is strictly cheaper at every starting grade s=0 through 4. -/
theorem cheaper {s w n v : ℕ} (grade : s ≤ 4) (wp : 0 < w)
    (eqn : 3^(s+2)*w+7=2^(n+6)*v) : 2^n*v < 2^s*w := by
  rw [pow_add (2:ℕ) n 6,show (2:ℕ)^6=64 by decide,show 2^n*64*v=64*(2^n*v) by ring] at eqn
  interval_cases s <;> norm_num at eqn ⊢ <;> omega

/-- When the crest exceeds the explicit clock bound, these are also the
unique pairs of independent clocks up to the entire displayed sum budget. -/
theorem total_clock {c n v : ℕ} (vp : 0 < v) (eqn : c+7=2^(n+6)*v) (phase : 9*3^n*v%4=3)
    (large : 3^(2*(n+8)) ≤ c) :
    CanonicalTowerMeetings.SumOptimal c 3 (n+8) ∧ CanonicalTowerMeetings.SumOptimal c 9 (n+8) := by
  have hit := direct vp eqn phase
  constructor
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (hit.adjacent.lower.trans hit.adjacent.upper.symm) hit.adjacent.earlier lim
  · intro i j lim
    exact OrdinaryAffineMeetingClocks.tower_sum_optimal (by decide) large
      (hit.gap.lower.trans hit.gap.upper.symm) hit.gap.earlier lim

private theorem floor_one {x n a i : ℕ} (ap : 0 < a) (start : T^[6] x=2^n*a-1) (hi : i ≤ n+8) :
    x ≤ 256*T^[i] x := by
  by_cases early : i ≤ 6
  · exact (worst_halvings x i).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 8 by omega)))
  let j:=min n (i-6)
  let f:=i-(6+j)
  have hj : j ≤ n := min_le_left _ _
  have hf : f ≤ 2 := by dsimp only [f,j];omega
  have e : i=f+(j+6) := by dsimp only [f,j];omega
  have rise : T^[6] x ≤ T^[j+6] x := by
    rw [iterate_add_apply,start];exact odd_run_survives n a ap j hj
  have last := (worst_halvings (T^[j+6] x) f).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hf))
  rw [←iterate_add_apply,←e] at last
  have h := (worst_halvings x 6).trans (Nat.mul_le_mul_left 64 rise)
  have r := h.trans (Nat.mul_le_mul_left 64 last)
  simpa only [←Nat.mul_assoc] using r

/-- Only the first six and the last two steps can lower the floor. -/
theorem floor {c n v : ℕ} (vp : 0 < v) (eqn : c+7=2^(n+6)*v) (i : ℕ) (hi : i ≤ n+8) :
    c-1 ≤ 256*T^[i] (c-1) ∧ c-1 ≤ 256*T^[i] (3*c-1) ∧ c-1 ≤ 256*T^[i] (9*c-1) := by
  obtain ⟨lo,adj,gap⟩ := starts vp eqn
  exact ⟨floor_one (by positivity) lo hi,(show c-1 ≤ 3*c-1 by omega).trans
    (floor_one (by positivity) adj hi),(show c-1 ≤ 9*c-1 by omega).trans (floor_one (by positivity) gap hi)⟩

#print axioms direct
#print axioms relay
#print axioms cheaper
#print axioms total_clock
#print axioms floor
end CollatzConjecture.ShortCanonicalTowerChart
