import Collatz.Community.Ledger.SparseBallotBinomial

/-! The finite three-block estimate for positive paths with a specified endpoint. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators

namespace Walk

theorem mass_split_ends (w : Walk) (a b c : ℕ) (P : List Bool → Prop) :
    w.mass (a+b+c) P=∑ s ∈ words a, w.weight s*
      (∑ u ∈ words c, w.weight u*w.mass b (fun t => P ((s++t)++u))) := by
  classical
  rw [Nat.add_assoc,w.mass_split]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [w.mass_split]
  unfold mass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro t ht
  simp only [List.append_assoc]
  by_cases h : P (s++(t++u)) <;> simp [h,mul_comm]

private theorem endpoint_constraints (w : Walk) {x y : ℝ} {s t u : List Bool}
    (h : w.Good x ((s++t)++u) ∧ x+w.displacement ((s++t)++u)=y) :
    w.Good x s ∧ w.reversed.Good y u.reverse ∧
      w.displacement t=y-x-w.displacement s-w.displacement u := by
  have outer := (w.good_append x (s++t) u).mp h.1
  have first := ((w.good_append x s t).mp outer.1).1
  have last : w.reversed.Good y u.reverse := w.good_reverse outer.2 (by
    rw [add_assoc,←w.displacement_append]
    exact h.2)
  have endpt := h.2
  rw [w.displacement_append,w.displacement_append] at endpt
  exact ⟨first,last,by linarith⟩

theorem mass_endpoint_bound (w : Walk) (a b c : ℕ) (x y D : ℝ)
    (point : ∀ z : ℝ, w.mass b (fun s => w.displacement s=z) ≤ D) :
    w.mass (a+b+c) (fun s => w.Good x s ∧ x+w.displacement s=y) ≤
      w.survive a x*w.reversed.survive c y*D := by
  classical
  let P := fun s : List Bool => w.Good x s ∧ x+w.displacement s=y
  change w.mass (a+b+c) P ≤ _
  rw [w.mass_split_ends,←w.mass_good,←w.reversed.mass_good]
  have bound (s u : List Bool) : w.mass b (fun t => P ((s++t)++u)) ≤
      if w.Good x s ∧ w.reversed.Good y u.reverse then D else 0 := by
    by_cases good : w.Good x s ∧ w.reversed.Good y u.reverse
    · rw [ite_eq_left good]
      apply (w.mass_mono b (Q := fun t => w.displacement t=y-x-w.displacement s-w.displacement u)
        (fun t _ h => (w.endpoint_constraints h).2.2)).trans
      exact point _
    · rw [ite_eq_right good,←w.mass_false b]
      exact w.mass_mono b (fun t _ h =>
        good ⟨(w.endpoint_constraints h).1,(w.endpoint_constraints h).2.1⟩)
  have inner (s : List Bool) :
      (∑ u ∈ words c, w.weight u*(if w.Good x s ∧ w.reversed.Good y u.reverse then D else 0)) =
        if w.Good x s then w.reversed.mass c (w.reversed.Good y)*D else 0 := by
    by_cases g : w.Good x s
    · rw [ite_eq_left g,w.mass_reversedWalk,←w.mass_reverse c (w.reversed.Good y)]
      unfold mass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : w.reversed.Good y u.reverse <;> simp [g,h]
    · simp [g]
  calc
    _ ≤ ∑ s ∈ words a, w.weight s*
        (∑ u ∈ words c, w.weight u*(if w.Good x s ∧ w.reversed.Good y u.reverse then D else 0)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (w.weight_nonneg s)
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left (bound s u) (w.weight_nonneg u)
    _ = _ := by
      simp only [inner]
      let K := w.reversed.mass c (w.reversed.Good y)*D
      change (∑ s ∈ words a, w.weight s*(if w.Good x s then K else 0)) = _
      rw [mul_assoc]
      change _ = w.mass a (w.Good x)*K
      unfold mass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases g : w.Good x s <;> simp [g]

end Walk

theorem bernoulli_displacement (p : ℝ) (hp : 0 < p) (h1 : p < 1) (s : List Bool) :
    (bernoulli p hp h1).displacement s=(s.count true:ℝ)-p*s.length := by
  rw [Walk.displacement_count]
  simp only [bernoulli]
  ring

private theorem displacement_mass_le (p : ℝ) (hp : 0 < p) (h1 : p < 1) (n : ℕ) (D : ℝ) (Dp : 0 ≤ D)
    (points : ∀ k, binomial p n k ≤ D) (z : ℝ) :
    (bernoulli p hp h1).mass n (fun s => (bernoulli p hp h1).displacement s=z) ≤ D := by
  let w := bernoulli p hp h1
  change w.mass n (fun s => w.displacement s=z) ≤ D
  by_cases feasible : ∃ s ∈ words n, w.displacement s=z
  · obtain ⟨s,hs,hit⟩ := feasible
    have compare := w.mass_congr n (P := fun t => w.displacement t=z)
      (Q := fun t => t.count true=s.count true) (by
        intro t ht
        change (bernoulli p hp h1).displacement t=z ↔ _
        change (bernoulli p hp h1).displacement s=z at hit
        rw [bernoulli_displacement] at hit ⊢
        rw [mem_words.mp ht] at *
        rw [mem_words.mp hs] at hit
        rw [←hit,sub_left_inj]
        exact Nat.cast_inj)
    rw [compare,show w.mass n (fun t => t.count true=s.count true)=binomial p n (s.count true)
      from bernoulli_mass_count p hp h1 _ _]
    exact points _
  · have zero := w.mass_congr n (P := fun s => w.displacement s=z) (Q := fun _ => False) (by
      intro s hs
      exact ⟨fun h => feasible ⟨s,hs,h⟩,False.elim⟩)
    rwa [zero,w.mass_false]

/-- A centered Bernoulli path that stays nonnegative and has an exact endpoint. -/
theorem ballot_kernel (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    ∃ C > 0, ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → 0 ≤ y →
      let w := bernoulli p hp h1
      w.mass n (fun s => w.Good x s ∧ x+w.displacement s=y) ≤
        C*(x+1)*(y+1)/(Real.sqrt ((n:ℝ)+1))^3 := by
  obtain ⟨B,Bp,binomialBound⟩ := binomial_upper p hp h1
  let w := bernoulli p hp h1
  let A := 1+4/w.variance
  let A' := 1+4/w.reversed.variance
  have Ap : 0 < A := by
    dsimp [A]
    have v := w.variance_positive
    positivity
  have Ap' : 0 < A' := by
    dsimp [A']
    have v := w.reversed.variance_positive
    positivity
  refine ⟨8*A*A'*B,by positivity,?_⟩
  intro n x y hx hy
  dsimp only
  change w.mass n (fun s => w.Good x s ∧ x+w.displacement s=y) ≤ _
  let q := n/3
  let r := n-2*q
  have split : q+r+q=n := by dsimp [q,r]; omega
  have qr : q ≤ r := by dsimp [q,r]; omega
  have nsize : (n:ℝ)+1 ≤ 4*((q:ℝ)+1) := by
    have h : n+1 ≤ 4*(q+1) := by dsimp [q]; omega
    exact_mod_cast h
  let L := Real.sqrt ((q:ℝ)+1)
  let M := Real.sqrt ((r:ℝ)+1)
  let G := Real.sqrt ((n:ℝ)+1)
  have lp : 0 < L := by dsimp [L]; positivity
  have mp : 0 < M := by dsimp [M]; positivity
  have gp : 0 < G := by dsimp [G]; positivity
  have lm : L ≤ M := Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ qr)
  have gL : G ≤ 2*L := by
    have sqrt4 : Real.sqrt (4:ℝ)=2 := by norm_num
    simpa only [G,L,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),sqrt4]
      using Real.sqrt_le_sqrt nsize
  have gM : G ≤ 2*M := gL.trans (mul_le_mul_of_nonneg_left lm (by norm_num))
  have upper := w.mass_endpoint_bound q r q x y (B/M)
    (displacement_mass_le p hp h1 r (B/M) (by positivity) (binomialBound r))
  rw [split] at upper
  apply upper.trans
  have first : w.survive q x ≤ A*(x+1)/L := w.survive_bound q x hx
  have last : w.reversed.survive q y ≤ A'*(y+1)/L := w.reversed.survive_bound q y hy
  have bound := mul_le_mul_of_nonneg_right
    (mul_le_mul first last (w.reversed.survive_unit q y).1 (by positivity)) (show 0 ≤ B/M by positivity)
  apply bound.trans
  change A*(x+1)/L*(A'*(y+1)/L)*(B/M) ≤ 8*A*A'*B*(x+1)*(y+1)/G^3
  have den : G^3 ≤ 8*(L*L*M) := by
    have m1 := mul_le_mul gL gL gp.le (by positivity : 0 ≤ 2*L)
    have m2 := mul_le_mul m1 gM gp.le (by positivity : 0 ≤ (2*L)*(2*L))
    nlinarith
  have num : 0 ≤ A*A'*B*(x+1)*(y+1) := by positivity
  have factor :
      A*(x+1)/L*(A'*(y+1)/L)*(B/M)=(A*A'*B*(x+1)*(y+1))/(L*L*M) := by
    field_simp
  rw [factor,div_le_div_iff₀ (by positivity) (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left den num
  nlinarith

#print axioms Walk.mass_endpoint_bound
#print axioms ballot_kernel

end CollatzConjecture.SparseBallot
