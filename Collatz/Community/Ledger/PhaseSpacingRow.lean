import Collatz.Community.Ledger.PhaseSpacing
import Collatz.Ledger.HLPhaseCap
import Mathlib.Logic.Function.Iterate

/-!
# From separated phase jumps to actual bounded odd gaps

Connect HLPhaseBudget.Row directly to PhaseSpacing.Envelope.realized.
Use every minimum only as a starting visit, advancing actual visits along
the Syracuse map. All phases keep their original prices. Finally transfer
the conclusion by a same-offset meeting to the given point.
-/


namespace CollatzConjecture.PhaseSpacing

/-- Along a visit starting at the minimum, the ratio of the actual score
to the phase minimum is a nonnegative integral power of two. -/
theorem visit_price {d e z : ℕ → ℕ} {K U : ℕ → ℝ}
    (odd : ∀ i, z i % 2 = 1) (pos : ∀ i, 1 ≤ e i)
    (value : ∀ i, 2^e i*z (i+1) = 3*z i + 1)
    (major : ∀ i, (z i : ℝ) ≤ K i)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ i ≥ b, K i - (z i : ℝ) < ε*K i)
    (kstep : ∀ i, 2^e i*K (i+1) = 3*K i) (upos : ∀ i, 0 < U i)
    (ustep : ∀ i, 2^d i*U (i+1) = 3*U i) (low : ∀ i, U i ≤ K i)
    (start : K 0 = U 0) : ∃ o : Orbit d U, o.z 0 = z 0 ∧ o.h 0 = 0 := by
  let h : ℕ → ℕ := Nat.rec 0 (fun i r => r+d i-e i)
  have step (i : ℕ) (ih : K i = 2^h i*U i) :
      e i + h (i+1) = h i + d i ∧ K (i+1) = 2^h (i+1)*U (i+1) := by
    have balance : 2^e i*K (i+1) = 2^(h i+d i)*U (i+1) := by
      rw [kstep i,ih,pow_add,mul_assoc,ustep i]
      ring
    have bound : e i ≤ h i+d i := by
      apply (pow_le_pow_iff_right₀ (show (1:ℝ)<2 by norm_num)).mp
      apply le_of_mul_le_mul_right _ (upos (i+1))
      rw [← balance]
      exact mul_le_mul_of_nonneg_left (low (i+1)) (by positivity)
    have eq : e i+h (i+1)=h i+d i := Nat.add_sub_of_le bound
    refine ⟨eq,?_⟩
    apply mul_left_cancel₀ (show (2:ℝ)^e i ≠ 0 by positivity)
    rw [balance,← mul_assoc,← pow_add,eq]
  have invariant (i : ℕ) : K i = 2^h i*U i := by
    induction i with
    | zero => simpa only [show h 0=0 from rfl,pow_zero,one_mul] using start
    | succ i ih => exact (step i ih).2
  have price (i : ℕ) : (z i : ℝ) ≤ 2^h i*U i := (major i).trans_eq (invariant i)
  have limit (ε : ℝ) (hp : 0 < ε) (b : ℕ) :
      ∃ i ≥ b, 2^h i*U i - (z i : ℝ) < ε*(2^h i*U i) := by
    obtain ⟨i,hi,hi'⟩ := lim ε hp b
    exact ⟨i,hi,by rw [← invariant i]; exact hi'⟩
  exact ⟨⟨z,e,h,odd,pos,fun i => (step i (invariant i)).1,value,price,limit⟩,rfl,rfl⟩


end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing
open Function

/-- Phase classes, raw minimum representatives, and score transport. -/
structure Classes (A : ℕ → ℕ → Prop) (S E : ℕ → ℕ) (K : ℕ → ℝ)
    (n d : ℕ → ℕ) : Prop where
  mem : ∀ i, A i (n i)
  least : ∀ i v, A i v → K (n i) ≤ K v
  odd : ∀ i v, A i v → v % 2 = 1
  unit : ∀ i v, A i v → v % 3 ≠ 0
  forward : ∀ i v, A i v → A (i+1) (S v)
  pos : ∀ i v, A i v → 1 ≤ E v
  step : ∀ i v, A i v → 2^E v*S v = 3*v+1
  kstep : ∀ i v, A i v → 2^E v*K (S v) = 3*K v
  major : ∀ i v, A i v → (v : ℝ) ≤ K v
  lim : ∀ i v, A i v → ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ j ≥ b,
    K (S^[j] v) - ((S^[j] v : ℕ) : ℝ) < ε*K (S^[j] v)
  parent : ∀ i j, 1 ≤ j → j < d i → (2^j*n (i+1))%9 ∉ ([4,7] : List ℕ)
  lo : ∀ i, 1 ≤ d i
  rate : ∀ i, 2^d i*K (n (i+1)) = 3*K (n i)

variable {A : ℕ → ℕ → Prop} {S E : ℕ → ℕ} {K : ℕ → ℝ} {n d : ℕ → ℕ}

private theorem Classes.positive (c : Classes A S E K n d) (i : ℕ) : 0 < K (n i) := by
  have o := c.odd i _ (c.mem i)
  have h : 0 < n i := by omega
  exact lt_of_lt_of_le (by exact_mod_cast h) (c.major i _ (c.mem i))

private theorem Classes.visit (c : Classes A S E K n d) {i v : ℕ} (m : A i v)
    (w : K v = K (n i)) :
    ∃ o : Orbit (fun j => d (i+j)) (fun j => K (n (i+j))), o.z 0 = v ∧ o.h 0 = 0 := by
  let z (j : ℕ) := S^[j] v
  have mem (j : ℕ) : A (i+j) (z j) := by
    induction j with
    | zero => exact m
    | succ j ih =>
      simpa only [z,iterate_succ_apply',Nat.add_succ] using c.forward _ _ ih
  refine visit_price (z := z) (e := fun j => E (z j)) (K := fun j => K (z j))
    (fun j => c.odd _ _ (mem j)) (fun j => c.pos _ _ (mem j)) ?_
    (fun j => c.major _ _ (mem j)) (c.lim i v m) ?_ (fun j => c.positive _)
    (fun j => c.rate _) (fun j => c.least _ _ (mem j)) w
  · intro j
    simpa only [z,iterate_succ_apply'] using c.step _ _ (mem j)
  · intro j
    simpa only [z,iterate_succ_apply'] using c.kstep _ _ (mem j)

private theorem Classes.exp (c : Classes A S E K n d) {i v : ℕ} (m : A i v)
    (w : K v = K (n i)) : E v ≤ d i := by
  have q := c.least _ _ (c.forward i v m)
  have r := c.kstep i v m
  have s := c.rate i
  rw [w, ← s] at r
  have t := mul_le_mul_of_nonneg_left q (show 0 ≤ (2:ℝ)^E v from by positivity)
  rw [r] at t
  exact (pow_le_pow_iff_right₀ (show (1:ℝ)<2 by norm_num)).mp
    (le_of_mul_le_mul_right t (c.positive _))

/-- Rechoose at digits one only. All comparisons still use the original scores. -/
theorem Classes.tighten (c : Classes A S E K n d)
    (first : d 0 = 1) (hi : ∀ i, d i ≤ 3)
    (sp : ∀ i, d i ≠ 1 → d (i+1) = 1) :
    ∃ x, Envelope x d (fun i => K (n i)) ∧ x 0 = n 0 ∧
      (∀ i, A i (x i) ∧ K (x i) = K (n i)) ∧
      (∀ i, d i ≠ 1 → x (i+1) = n (i+1)) := by
  let x : ℕ → ℕ := Nat.rec (n 0) (fun i v => if d i = 1 then S v else n (i+1))
  have go (i : ℕ) (h : d i = 1) : x (i+1) = S (x i) := ite_eq_left h
  have jump (i : ℕ) (h : d i ≠ 1) : x (i+1) = n (i+1) := ite_eq_right h
  have mem (i : ℕ) : A i (x i) ∧ K (x i) = K (n i) := by
    induction i with
    | zero => exact ⟨c.mem 0,rfl⟩
    | succ i ih =>
      by_cases h : d i = 1
      · rw [go i h]
        refine ⟨c.forward _ _ ih.1,?_⟩
        have e := c.exp ih.1 ih.2
        have p := c.pos _ _ ih.1
        have a := c.kstep _ _ ih.1
        rw [show E (x i) = d i by omega,ih.2,← c.rate i] at a
        exact mul_left_cancel₀ (by positivity : (2:ℝ)^d i ≠ 0) a
      · rw [jump i h]
        exact ⟨c.mem _,rfl⟩
  have one (i : ℕ) (h : d i = 1) : 2*x (i+1) = 3*x i+1 := by
    have e := c.exp (mem i).1 (mem i).2
    have p := c.pos _ _ (mem i).1
    have a := c.step _ _ (mem i).1
    rw [show E (x i) = 1 by omega,pow_one,← go i h] at a
    exact a
  refine ⟨x,⟨fun i => c.odd _ _ (mem i).1, fun i => c.unit _ _ (mem i).1,
    ?_,?_,c.lo,fun i => (hi i).trans (by decide),?_,c.positive,c.rate,
    fun i => c.visit (mem i).1 (mem i).2⟩,rfl,mem,jump⟩
  · rintro (_|i) h
    · exact False.elim (h first)
    · have r := one i (by by_contra hn; exact h (sp i hn))
      omega
  · intro i j p q
    rw [jump i (by omega)]
    exact c.parent _ _ p q
  · intro i h
    have a := one i h
    rw [fee,h,pow_one]
    omega


/-- The phase track and the forward orbit from the *original* opening minimum
agree on prices, and the actual exponent equals the phase digit at every step. -/
theorem Classes.actual (c : Classes A S E K n d)
    (first : d 0 = 1) (hi : ∀ i, d i ≤ 3)
    (res : ∀ i, d i = 3 → n (i+1)%9=7)
    (sp : ∀ i, d i ≠ 1 → d (i+1) = 1)
    (long : ∀ i, d i = 3 → ∀ j : ℕ, 1 ≤ j → j ≤ 3 → d (i+j) = 1) :
    ∀ i, d i ≤ 2 ∧ E (S^[i] (n 0)) = d i ∧ K (S^[i] (n 0)) = K (n i) := by
  obtain ⟨x,m,start,mem,jump⟩ := c.tighten first hi sp
  have fin := m.realized hi (fun i h => by rw [jump i (by omega)]; exact res i h) sp long
  have aux (i : ℕ) : E (x i) = d i ∧ S (x i) = x (i+1) := by
    have q := (c.step _ _ (mem i).1).trans (fin i).2.symm
    have e := c.exp (mem i).1 (mem i).2
    have r : E (x i) = d i := by
      by_contra hn
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show E (x i)+1 ≤ d i by omega)
      rw [ht, pow_add,pow_succ,mul_assoc,mul_assoc] at q
      have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^E (x i)) q
      have odd := c.odd _ _ (c.forward _ _ (mem i).1)
      omega
    rw [r] at q
    exact ⟨r,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^d i) q⟩
  have it (i : ℕ) : S^[i] (n 0) = x i := by
    induction i with
    | zero => exact start.symm
    | succ i ih => rw [iterate_succ_apply',ih,(aux i).2]
  intro i
  rw [it]
  exact ⟨(fin i).1,(aux i).1,(mem i).2⟩

#print axioms Classes.actual
end CollatzConjecture.PhaseSpacing

namespace CollatzConjecture.PhaseSpacing
open Function Erdos1135.Tao HLPhaseBudget

/-- The relative score defect gets arbitrarily small along the odd returns. -/
private theorem late_visit {v : ℕ} (odd : Odd v) (hu : HasUnboundedOrbit v)
    (ε : ℝ) (he : 0 < ε) (b : ℕ) :
    ∃ j ≥ b, K (syracuse^[j] v) - ((syracuse^[j] v : ℕ) : ℝ) <
      ε*K (syracuse^[j] v) := by
  have price : 0 < K v := lt_of_lt_of_le
    (by exact_mod_cast odd.pos) (shortcutLimitScore_ge_start odd.pos hu)
  have hit : ∃ t, (1-ε)*K v < shortcutEndpointScore t v := by
    by_contra! h
    have hb : K v ≤ (1-ε)*K v := by
      unfold K shortcutLimitScore
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨t,rfl⟩
      exact h t
    nlinarith only [hb,mul_pos he price]
  obtain ⟨t,ht⟩ := hit
  have time (j : ℕ) : Odd (syracuse^[j] v) ∧
      ∃ r ≥ j, shortcutStep^[r] v = syracuse^[j] v := by
    induction j with
    | zero => exact ⟨odd,0,le_rfl,rfl⟩
    | succ j ih =>
      obtain ⟨o,r,le,h⟩ := ih
      have p := syracuseExponent_pos_of_odd o
      rw [iterate_succ_apply']
      refine ⟨syracuse_odd _,syracuseExponent (syracuse^[j] v)+r,by omega,?_⟩
      rw [iterate_add_apply,h,(shortcut_syracuse_return o).1]
  obtain ⟨_,r,le,h⟩ := time (b+t)
  refine ⟨b+t,by omega,?_⟩
  have g : (1-ε)*shortcutLimitScore v < shortcutEndpointScore r v := ht.trans_le (shortcutEndpointScore_mono v (show t ≤ r by omega))
  let q := (2:ℝ)^r/3^shortcutOddCount r v
  have eq : shortcutEndpointScore r v = q * (shortcutStep^[r] v : ℝ) := by
    unfold shortcutEndpointScore q
    ring
  rw [eq,shortcutLimitScore_iterate odd.pos hu r] at g
  rw [← h]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ q by unfold q; positivity)
  change (1-ε)*(q*K (shortcutStep^[r] v)) <
    q * (shortcutStep^[r] v : ℝ) at g
  linarith only [g]

variable {a : ℕ} {b : ℤ} {n d : ℕ → ℕ}

/-- All inputs are furnished by the existing minimum-score row. -/
theorem of_row (r : Row a b n d) :
    Classes (fun i v => Point a (b+↑i) v) syracuse syracuseExponent K n d := by
  refine ⟨r.point,r.least,fun i v p => Nat.odd_iff.mp p.odd,
    fun i v p => fun h => p.unit (Nat.dvd_of_mod_eq_zero h),
    fun i v p => p.iter 1, fun i v p => syracuseExponent_pos_of_odd p.odd,
    fun i v _ => two_pow_syracuseExponent_mul_syracuse v,
    ?_,fun i v p => shortcutLimitScore_ge_start p.odd.pos (p.phase.hasUnboundedOrbit r.escape),
    fun i v p => late_visit p.odd (p.phase.hasUnboundedOrbit r.escape),?_,r.pos,?_⟩
  · intro i v p
    have eq : K (syracuse v) = 3/(2:ℝ)^syracuseExponent v * K v :=
      shortcutLimitScore_syracuse_eq p.odd (p.phase.hasUnboundedOrbit r.escape)
    rw [eq]
    field_simp
  · intro i j lo lt mem
    obtain ⟨z,o,u,h,e⟩ :=
      (exists_syracuse_odd_unit_parent_at_exponent_iff (r.point (i+1)).odd lo).mpr
        (by simpa using mem)
    have le := (r.cap i).trans (leastOddUnitParentExponent_le_of_syracuse_eq o u h)
    omega
  · intro i
    rw [r.step i]
    field_simp

/-- Actual digits and scores, using only spacing and the landed phase cap. -/
theorem row_actual (r : Row a b n d) (first : d 0 = 1)
    (sp : ∀ i, d i ≠ 1 → d (i+1) = 1)
    (long : ∀ i, d i = 3 → ∀ j : ℕ, 1 ≤ j → j ≤ 3 → d (i+j) = 1) :
    ∀ i, d i ≤ 2 ∧ syracuseExponent (syracuse^[i] (n 0)) = d i ∧
      K (syracuse^[i] (n 0)) = K (n i) :=
  (of_row r).actual first r.three (fun i => ((r.arrival (i+1)).cap r).2) sp long

private theorem shifted (r : Row a b n d) (t : ℕ) :
    Row a (b+↑t) (fun i => n (t+i)) (fun i => d (t+i)) := by
  refine ⟨r.escape,?_,?_,fun i => r.pos _,fun i => r.cap _,fun i => r.step _⟩
  · intro i
    simpa only [Nat.cast_add,add_assoc] using r.point (t+i)
  · intro i v p
    apply r.least
    simpa only [Nat.cast_add,add_assoc] using p

/-- Tail result on the original visitor. Equal offsets force eventual
agreement, so there is no requirement that this visitor itself minimizes. -/
theorem bounded_on_row (r : Row a b n d) {x : ℕ} (p : Point a b x)
    (m : ℕ) (sp : ∀ i ≥ m, d i ≠ 1 → d (i+1) = 1)
    (long : ∀ i ≥ m, d i = 3 → ∀ j : ℕ, 1 ≤ j → j ≤ 3 → d (i+j) = 1) :
    ∃ N : ℕ, ∀ i ≥ N, syracuseExponent (syracuse^[i] x) ≤ 2 := by
  obtain ⟨t,le,first⟩ : ∃ t ≥ m, d t = 1 := by
    by_cases h : d m = 1
    · exact ⟨m,le_rfl,h⟩
    exact ⟨m+1,by omega,sp m le_rfl h⟩
  have q := row_actual (shifted r t) first
    (fun i => sp (t+i) (by omega))
    (fun i h j lo hi => by
      simpa only [Nat.add_assoc] using long (t+i) (by omega) h j lo hi)
  have px : Point a (b+↑t) (syracuse^[t] x) := by
    simpa using Point.iter (b:=b) (i:=0) (by simpa using p : Point a (b+↑(0:ℕ)) x) t
  obtain ⟨k,meet⟩ := exists_syracuse_common_hit_of_same_oddOffset px.odd (r.point t).odd
    px.phase (r.point t).phase
  refine ⟨k+t,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm (k+t) j,iterate_add_apply,iterate_add_apply,meet,← iterate_add_apply]
  exact (q (j+k)).2.1.le.trans (q (j+k)).1

#print axioms of_row
#print axioms row_actual
#print axioms bounded_on_row
end CollatzConjecture.PhaseSpacing
