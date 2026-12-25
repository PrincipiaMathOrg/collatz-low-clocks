import Collatz.Ledger.HLPhaseChain
import Collatz.Ledger.HLRestartCrowd

/-!
# A signed clock identity detecting large gaps

The same two visitors at each phase work for all later horizons.
The total is signed. In particular an upper bound suffices, and
there is no need for a uniform bound on the number of live pairs.
-/

namespace CollatzConjecture.HLPhaseFlux

open Function Finset Erdos1135.Tao HLPhaseBudget

variable {a i j x y k t e s : ℕ} {b : ℤ} {n d X Z : Seq}

noncomputable def delta (X Z : Seq) (i k : ℕ) : ℤ :=
  (C (Z i) k : ℤ) - C (X i) k

noncomputable def total (X Z : Seq) (i k : ℕ) : ℤ :=
  ∑ j ∈ range k, delta X Z (i+j) (k-j)

def date (d : Seq) (i k : ℕ) := ∑ j ∈ range k, d (i+j)

theorem total_step (X Z : Seq) (i k : ℕ) :
    total X Z i (k+1) = total X Z (i+1) k + delta X Z i (k+1) := by
  unfold total
  rw [sum_range_succ']
  simp only [Nat.add_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show i+(j+1)=i+1+j by omega]

theorem Chain.identity (v : Chain a b n d X Z) (i k : ℕ) :
    total X Z i k + C (X i) k = (date d i k:ℤ) + H (X (i+k)) := by
  induction k generalizing i with
  | zero => simp [total,date,C]
  | succ k ih =>
    have q : date d i (k+1) = date d (i+1) k + d i := by
      unfold date
      rw [sum_range_succ']
      simp only [Nat.add_zero]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show i+(j+1)=i+1+j by omega]
    rw [total_step,delta,v.pass,q,show i+k.succ=i+1+k by omega]
    have := ih (i+1)
    omega

theorem next_C (x k : ℕ) :
    C x (k+1)+H (syracuse^[k] x) =
      C x k+syracuseExponent (syracuse^[k] x)+H (syracuse^[k+1] x) := by
  induction k generalizing x with
  | zero => simp [C]; omega
  | succ k ih =>
    have q := ih (syracuse x)
    rw [← iterate_succ_apply,← iterate_succ_apply] at q
    rw [C,show C x (k+1)=syracuseExponent x+C (syracuse x) k by rw [C]]
    simp only [Nat.succ_eq_add_one] at q ⊢
    omega

theorem trace (r : Row a b n d) (p : At a b n i x 0) (k : ℕ) :
    ∃ s, At a b n (i+k) (syracuse^[k] x) s ∧
      C x k+s = date d i k+H (syracuse^[k] x) := by
  induction k with
  | zero => exact ⟨0,p,by simp [C,date]⟩
  | succ k ih =>
    obtain ⟨s,u,w⟩ := ih
    have := u.allow r
    have q := next_C x k
    have z : date d i (k+1)=date d i k+d (i+k) := sum_range_succ _ _
    refine ⟨s+d (i+k)-syracuseExponent (syracuse^[k] x),?_,by omega⟩
    rw [iterate_succ_apply',← Nat.add_assoc]
    exact u.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _) (by omega)

theorem Chain.price (v : Chain a b n d X Z) (r : Row a b n d) (i k : ℕ) :
    ∃ s, At a b n (i+k) (syracuse^[k] (X i)) s ∧
      total X Z i k + H (syracuse^[k] (X i)) = (s:ℤ) + H (X (i+k)) := by
  obtain ⟨s,u,q⟩ := trace r (v.unit i) k
  have := v.identity i k
  exact ⟨s,u,by omega⟩

theorem Chain.gap (v : Chain a b n d X Z) (r : Row a b n d) (i k : ℕ) :
    (syracuseExponent (syracuse^[k+1] (X i)):ℤ) + H (X (i+k)) ≤
      total X Z i k + d (i+k) + d (i+k+1) := by
  obtain ⟨s,u,q⟩ := v.price r i k
  have l := u.allow r
  have := (bound (syracuse^[k] (X i))).1
  have h := u.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _)
    (t:=s+d (i+k)-syracuseExponent (syracuse^[k] (X i))) (by omega)
  have z := h.allow r
  rw [iterate_succ_apply']
  omega

#print axioms total_step
#print axioms Chain.identity
#print axioms next_C
#print axioms trace
#print axioms Chain.price
#print axioms Chain.gap

open HLRestartCrowd (clock ticks)

theorem raw (x k : ℕ) :
    C x k = clock x k + H (syracuse^[k] x) := by
  induction k with
  | zero => simp [C,clock]
  | succ k ih =>
    have q := next_C x k
    rw [clock]
    omega

theorem Chain.merged (v : Chain a b n d X Z) (r : Row a b n d)
    (eq : syracuse^[k] (X i)=syracuse^[k] (Z i)) : delta X Z i k=0 := by
  have u := v.unit i
  obtain ⟨o,t⟩ := v.other i
  obtain ⟨_,hx,nx,_⟩ := ticks u.1.odd k
  obtain ⟨_,hz,nz,_⟩ := ticks o k
  have f := shortcutLimitScore_iterate_eq_gain_mul u.1.odd.pos
    (u.1.phase.hasUnboundedOrbit r.escape) (clock (X i) k)
  have g := shortcutLimitScore_iterate_eq_gain_mul o.pos
    (t.1.hasUnboundedOrbit r.escape) (clock (Z i) k)
  rw [hx,nx,eq] at f
  rw [hz,nz] at g
  have p : K (X i) = K (n i) := by simpa using u.2
  have q := g.symm.trans f
  change (3:ℝ)^k / 2^clock (Z i) k * K (Z i) =
    3^k / 2^clock (X i) k * K (X i) at q
  rw [t.2,p] at q
  have w := mul_right_cancel₀ ((r.point i).score r.escape).ne' q
  have t₀ : (2:ℝ)^clock (X i) k = 2^clock (Z i) k := by
    field_simp at w
    exact w
  have z := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective t₀
  rw [delta,raw,raw,eq,z,sub_self]

theorem Chain.finite (v : Chain a b n d X Z) (r : Row a b n d) (i : ℕ) :
    ∃ m, ∀ k ≥ m, delta X Z i k=0 := by
  have u := (v.unit i).1
  obtain ⟨o,t⟩ := v.other i
  obtain ⟨m,c⟩ := exists_syracuse_common_hit_of_same_oddOffset u.odd o u.phase t.1
  refine ⟨m,fun k l => v.merged r ?_⟩
  rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,c]

theorem Chain.actual (v : Chain a b n d X Z) (r : Row a b n d)
    (p : Point a (b+i) x) :
    ∃ M, ∀ k ≥ M, (syracuseExponent (syracuse^[k+1] x):ℤ) ≤ total X Z i k + 6 := by
  obtain ⟨M,q⟩ := HLRestartTies.common r p
  refine ⟨M,fun k l => ?_⟩
  rw [q _ (v.unit i) (k+1) (by omega)]
  have := v.gap r i k
  have := r.three (i+k)
  have := r.three (i+k+1)
  omega

#print axioms raw
#print axioms Chain.merged
#print axioms Chain.finite
#print axioms Chain.actual

/-- The same bound holds at every preceding horizon, allowing
only the phase surplus accumulated since it. -/
theorem Chain.later (v : Chain a b n d X Z) (r : Row a b n d) (i k t : ℕ) :
    ∃ s, At a b n (i+k+1+t) (syracuse^[k+1+t] (X i)) s ∧
      (s:ℤ) + H (X (i+k)) ≤ total X Z i k + d (i+k) + HLRestartBridge.surplus d (i+k+1) t := by
  induction t with
  | zero =>
    obtain ⟨s,u,q⟩ := v.price r i k
    have h := u.allow r
    have := (bound (syracuse^[k] (X i))).1
    rw [Nat.add_zero,Nat.add_zero,iterate_succ_apply',HLRestartBridge.surplus]
    exact ⟨s+d (i+k)-syracuseExponent (syracuse^[k] (X i)),
      u.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _) (by omega), by omega⟩
  | succ t ih =>
    obtain ⟨s,u,q⟩ := ih
    have h := u.allow r
    have := syracuseExponent_pos_of_odd u.1.odd
    rw [← Nat.add_assoc,← Nat.add_assoc (k+1) t 1,iterate_succ_apply',HLRestartBridge.surplus]
    exact ⟨s+d (i+k+1+t)-syracuseExponent (syracuse^[k+1+t] (X i)),
      u.move r (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _) (by omega), by omega⟩

theorem Chain.window (v : Chain a b n d X Z) (r : Row a b n d)
    (p : Point a (b+i) x) :
    ∃ M : ℕ, ∀ k t : ℕ, M ≤ k+t →
      (syracuseExponent (syracuse^[k+t+1] x):ℤ) ≤ total X Z i k + 6 + 2*t := by
  obtain ⟨M,q⟩ := HLRestartTies.common r p
  refine ⟨M,fun k t l => ?_⟩
  rw [q _ (v.unit i) (k+t+1) (by omega),show k+t+1=k+1+t by omega]
  obtain ⟨s,u,h⟩ := v.later r i k t
  have := r.three (i+k)
  have := r.three (i+k+1+t)
  have := HLRestartBridge.surplus_le r (i+k+1) t
  have := u.allow r
  omega

theorem Chain.high (v : Chain a b n d X Z) (r : Row a b n d)
    (p : Point a (b+i) x)
    (big : ∀ m B : ℕ, ∃ j ≥ m, B < syracuseExponent (syracuse^[j] x)) :
    ∀ m w B : ℕ, ∃ k ≥ m, ∀ t ≤ w, (B:ℤ) < total X Z i (k+t) := by
  intro m w B
  obtain ⟨M,q⟩ := v.window r p
  obtain ⟨j,h,u⟩ := big (M+m+w+1) (B+6+2*w)
  refine ⟨j-w-1,by omega,fun t l => ?_⟩
  have z := q (j-w-1+t) (w-t) (by omega)
  rw [show j-w-1+t+(w-t)+1=j by omega] at z
  omega

#print axioms Chain.later
#print axioms Chain.window
#print axioms Chain.high

end CollatzConjecture.HLPhaseFlux
