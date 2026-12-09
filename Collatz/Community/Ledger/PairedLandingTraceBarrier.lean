import Collatz.Community.Ledger.PMinimalSourceFloor

/-! Exact trace-budget obstruction for existing paired-landing part
think-038a03913fe8. EverVisits5 barrier proposed by kolpakovalexander;
GPT-6.1-Sol formalization, including arbitrary pooled intersection chains
and the all-height next-clock counterexample. This alone does not prove
an asymptotic residual matching or close either global Collatz obligation. -/
namespace CollatzConjecture.PairedLandingTraceBarrier
open Function
set_option autoImplicit false
set_option maxHeartbeats 200000

def HitsFive (n : ℕ) : Prop := ∃ k, shortcutStep^[k] n=5
def Shell (B v : ℕ) : Prop := B<2*v ∧ v≤B
def TraceMeets (h v w : ℕ) : Prop :=
  ∃ a≤h, ∃ b≤h, shortcutStep^[a] v=shortcutStep^[b] w
def TraceLink (B h v w : ℕ) : Prop := Shell B v ∧ Shell B w ∧ TraceMeets h v w

theorem step_lower (n : ℕ) : n≤2*shortcutStep n := by
  unfold shortcutStep
  split_ifs with he
  · have hh := Nat.even_iff.mp he
    omega
  · omega

theorem dyadic_lower (n k : ℕ) : n≤2^k*shortcutStep^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs : shortcutStep^[k] n≤2*shortcutStep^[k+1] n := by
        simpa only [iterate_succ_apply'] using step_lower (shortcutStep^[k] n)
      calc
        n≤2^k*shortcutStep^[k] n := ih
        _≤2^k*(2*shortcutStep^[k+1] n) := Nat.mul_le_mul_left _ hs
        _=2^(k+1)*shortcutStep^[k+1] n := by rw [pow_succ]; ring

theorem trace_tail_gt_five (B h v r : ℕ) (hbudget : 5*2^h≤B)
    (hv : Shell B v) (hr : r<h) : 5<shortcutStep^[r] v := by
  by_contra hn
  have hle : shortcutStep^[r] v≤5 := by omega
  have hd := dyadic_lower v r
  have hmul := Nat.mul_le_mul_left (2^r) hle
  have hfirst : 2*v≤5*2^(r+1) := by rw [pow_succ]; nlinarith only [hd,hmul]
  have hp : (2:ℕ)^(r+1)≤2^h := pow_le_pow_right' (by decide) (by omega)
  have hsecond := Nat.mul_le_mul_left 5 hp
  have hvs := hv.1
  omega

theorem hits_five_step (n : ℕ) (hn : n≠5) : HitsFive n ↔ HitsFive (shortcutStep n) := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => exact False.elim (hn hk)
    | succ k => exact ⟨k,by simpa only [iterate_succ_apply] using hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by simpa only [iterate_succ_apply] using hk⟩

theorem trace_color (B h v : ℕ) (hbudget : 5*2^h≤B) (hv : Shell B v) :
    ∀ r≤h, HitsFive (shortcutStep^[r] v) ↔ HitsFive v := by
  intro r
  induction r with
  | zero => intro _; exact Iff.rfl
  | succ r ih =>
      intro hr
      have hn : shortcutStep^[r] v≠5 := by
        have hh := trace_tail_gt_five B h v r hbudget hv (by omega)
        omega
      have hs := (hits_five_step (shortcutStep^[r] v) hn).symm
      have hs' : HitsFive (shortcutStep^[r+1] v) ↔ HitsFive (shortcutStep^[r] v) := by
        simpa only [iterate_succ_apply'] using hs
      exact hs'.trans (ih (by omega))

/-- The two witnesses may use independent clocks anywhere in their traces. -/
theorem trace_meets_color (B h v w : ℕ) (hbudget : 5*2^h≤B)
    (hv : Shell B v) (hw : Shell B w) (hmeet : TraceMeets h v w) :
    HitsFive v ↔ HitsFive w := by
  obtain ⟨a,ha,b,hb,heq⟩ := hmeet
  have hcv := trace_color B h v hbudget hv a ha
  have hcw := trace_color B h w hbudget hw b hb
  rw [heq] at hcv
  exact hcv.symm.trans hcw

/-- Pooling an arbitrarily long chain of literal intersections cannot
cross the color barrier. No fixed component-size/depth restriction occurs. -/
theorem pooled_component_color (B h v w : ℕ) (hbudget : 5*2^h≤B)
    (hpath : Relation.ReflTransGen (TraceLink B h) v w) : HitsFive v ↔ HitsFive w := by
  induction hpath with
  | refl => exact Iff.rfl
  | @tail b c hab hbc ih =>
      exact ih.trans (trace_meets_color B h b c hbudget hbc.1 hbc.2.1 hbc.2.2)

theorem opposite_colors_unresolved (B h v w : ℕ) (hbudget : 5*2^h≤B)
    (hv : HitsFive v) (hw : ¬HitsFive w) :
    ¬Relation.ReflTransGen (TraceLink B h) v w := by
  intro hp
  exact hw ((pooled_component_color B h v w hbudget hp).mp hv)

theorem not_hits_five_eight : ¬HitsFive 8 := by
  have aux : ∀ k, shortcutStep^[k] 8=8 ∨ shortcutStep^[k] 8=4 ∨
      shortcutStep^[k] 8=2 ∨ shortcutStep^[k] 8=1 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
        rw [iterate_succ_apply']
        rcases ih with he|he|he|he <;> rw [he] <;> norm_num [shortcutStep]
  rintro ⟨k,hk⟩
  have hh := aux k
  omega

theorem not_hits_five_eight_doubled (k : ℕ) : ¬HitsFive (2^k*8) := by
  induction k with
  | zero => simpa using not_hits_five_eight
  | succ k ih =>
      have hp : 1≤(2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
      have hn : 2^(k+1)*8≠5 := by rw [pow_succ]; nlinarith only [hp]
      have hs : shortcutStep (2^(k+1)*8)=2^k*8 := by
        have hh := PMinimalSourceFloor.doubling_ancestor 1 (2^k*8)
        rw [pow_succ,show 2^k*2*8=2*(2^k*8) by ring]
        simpa only [iterate_one,pow_one] using hh
      rw [hits_five_step _ hn,hs]
      exact ih

/-- On EVERY dyadic scale B=8*2^h, one additional recorded step admits an
actual opposite-color intersection: 5*2^h and8*2^h meet at8 at clocks h+1,h.
Thus this particular invariant obstruction ends at that exact next step. -/
theorem sharp_next_clock (h : ℕ) :
    Shell (8*2^h) (5*2^h) ∧ Shell (8*2^h) (8*2^h) ∧
    HitsFive (5*2^h) ∧ ¬HitsFive (8*2^h) ∧
    TraceMeets (h+1) (5*2^h) (8*2^h) := by
  have hp : 0<(2:ℕ)^h := by positivity
  have hfive : shortcutStep^[h] (5*2^h)=5 := by
    simpa only [mul_comm] using PMinimalSourceFloor.doubling_ancestor h 5
  have height : shortcutStep^[h] (8*2^h)=8 := by
    simpa only [mul_comm] using PMinimalSourceFloor.doubling_ancestor h 8
  refine ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,le_rfl⟩,⟨h,hfive⟩,?_,?_⟩
  · simpa only [mul_comm] using not_hits_five_eight_doubled h
  · refine ⟨h+1,le_rfl,h,by omega,?_⟩
    rw [iterate_succ_apply',hfive,height]
    norm_num [shortcutStep]

#print axioms trace_tail_gt_five
#print axioms pooled_component_color
#print axioms opposite_colors_unresolved
#print axioms sharp_next_clock
end CollatzConjecture.PairedLandingTraceBarrier
