import Collatz.Community.Ledger.SparseGateWeightedPaths

/-! A clipped-distance dual certificate applies to all finite signed real
flows with prescribed divergence, without connectivity assumptions. -/
namespace CollatzConjecture.SparseGateFlowCost
open SparseGateReachDensity SparseGateWeightedPaths

private def candidates (gate : ℕ → Prop) (w : ℕ → ℝ) (R : ℝ) (x : ℕ) : Set ℝ :=
  {v | v=R ∨ ∃ p, Path gate x p 1 ∧ v=(p.map w).sum}

noncomputable def distance (gate : ℕ → Prop) (w : ℕ → ℝ) (R : ℝ) (x : ℕ) : ℝ :=
  sInf (candidates gate w R x)

private theorem nonempty (gate : ℕ → Prop) (w : ℕ → ℝ) (R : ℝ) (x : ℕ) :
    (candidates gate w R x).Nonempty := ⟨R,Or.inl rfl⟩

private theorem cost_nonneg {w : ℕ → ℝ} (hw : ∀ b, 0 ≤ w b) (p : List ℕ) : 0 ≤ (p.map w).sum := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
  exact hw b

private theorem bounded {gate : ℕ → Prop} {w : ℕ → ℝ} {R : ℝ} {x : ℕ} (hw : ∀ b, 0 ≤ w b) :
    BddBelow (candidates gate w R x) := by
  refine ⟨min 0 R,?_⟩
  rintro v (rfl|⟨p,_,rfl⟩)
  · exact min_le_right ..
  · exact (min_le_left ..).trans (cost_nonneg hw p)

theorem le_clip (gate : ℕ → Prop) (w : ℕ → ℝ) (R : ℝ) (x : ℕ) (hw : ∀ b, 0 ≤ w b) : distance gate w R x ≤ R :=
  csInf_le (bounded hw) (Or.inl rfl)

theorem le_path {gate : ℕ → Prop} {w : ℕ → ℝ} {R : ℝ} {x : ℕ} {p : List ℕ}
    (hw : ∀ b, 0 ≤ w b) (walk : Path gate x p 1) : distance gate w R x ≤ (p.map w).sum :=
  csInf_le (bounded hw) (Or.inr ⟨p,walk,rfl⟩)

private theorem at_one {gate : ℕ → Prop} {w : ℕ → ℝ} {R : ℝ} (hw : ∀ b, 0 ≤ w b) (hR : 0 ≤ R) :
    distance gate w R 1=0 := by
  apply le_antisymm
  · simpa using le_path (w:=w) (R:=R) hw (Path.nil (gate:=gate) 1)
  · apply le_csInf (nonempty ..)
    rintro v (rfl|⟨p,_,rfl⟩)
    · exact hR
    · exact cost_nonneg hw p

private theorem reverse {gate : ℕ → Prop} {x y b : ℕ} (h : pricedEdge gate x y b) :
    pricedEdge gate y x b := by
  rcases h with h|h|⟨g,h|h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨g,Or.inr h⟩)
  · exact Or.inr (Or.inr ⟨g,Or.inl h⟩)

private theorem one_side {gate : ℕ → Prop} {w : ℕ → ℝ} {R : ℝ} {x y b : ℕ}
    (hw : ∀ b, 0 ≤ w b) (h : pricedEdge gate x y b) :
    distance gate w R x - w b ≤ distance gate w R y := by
  apply le_csInf (nonempty ..)
  rintro v (e|⟨p,walk,rfl⟩)
  · subst v
    have pos := hw b
    have cap := le_clip gate w R x hw
    linarith
  · have cap := le_path (w:=w) (R:=R) hw (Path.cons h walk)
    simp only [List.map_cons,List.sum_cons] at cap ⊢
    linarith

theorem edge_lipschitz {gate : ℕ → Prop} {w : ℕ → ℝ} {R : ℝ} {x y b : ℕ}
    (hw : ∀ b, 0 ≤ w b) (h : pricedEdge gate x y b) :
    |distance gate w R x-distance gate w R y| ≤ w b := by
  have left := one_side (w:=w) (R:=R) hw h
  have right := one_side (w:=w) (R:=R) hw (reverse h)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Column where
  src : ℕ
  dst : ℕ
  input : ℕ
  coefficient : ℝ

noncomputable def divergence {N : ℕ} (cols : Fin N → Column) : ℕ →₀ ℝ :=
  ∑ i, (Finsupp.single (cols i).src (cols i).coefficient -
    Finsupp.single (cols i).dst (cols i).coefficient)

noncomputable def flowCost {N : ℕ} (w : ℕ → ℝ) (cols : Fin N → Column) : ℝ :=
  ∑ i, |(cols i).coefficient| * w (cols i).input

theorem distance_le_flow {gate : ℕ → Prop} {w : ℕ → ℝ} {R : ℝ} (hw : ∀ b, 0 ≤ w b) (hR : 0 ≤ R)
    {n N : ℕ} (cols : Fin N → Column)
    (valid : ∀ i, pricedEdge gate (cols i).src (cols i).dst (cols i).input)
    (bd : divergence cols=Finsupp.single n 1-Finsupp.single 1 1) :
    distance gate w R n ≤ flowCost w cols := by
  classical
  let D := distance gate w R
  let eval := Finsupp.linearCombination ℝ D
  have balance := congrArg eval bd
  simp only [divergence,eval,map_sum,map_sub,Finsupp.linearCombination_single,
    smul_eq_mul,one_mul] at balance
  have origin : D 1=0 := at_one hw hR
  rw [origin,sub_zero] at balance
  change D n ≤ _
  rw [←balance]
  apply Finset.sum_le_sum
  intro i _
  have e := edge_lipschitz (w:=w) (R:=R) hw (valid i)
  change |D (cols i).src-D (cols i).dst| ≤ _ at e
  calc
    _ = (cols i).coefficient * (D (cols i).src-D (cols i).dst) := by ring
    _ ≤ |(cols i).coefficient * (D (cols i).src-D (cols i).dst)| := le_abs_self _
    _ = _ := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left e (abs_nonneg _)

theorem crossing_flow_of_price {gate : ℕ → Prop} {L n : ℕ}
    (large : 64 ≤ n) (reject : rejecting gate L n) {w : ℕ → ℝ} (hw : ∀ b, 0 ≤ w b) {fee : ℝ} (hfee : 0 ≤ fee)
    (localBound : ∀ b, n ≤ 576*b → fee ≤ w b)
    {N : ℕ} (cols : Fin N → Column)
    (valid : ∀ i, pricedEdge gate (cols i).src (cols i).dst (cols i).input)
    (bd : divergence cols=Finsupp.single n 1-Finsupp.single 1 1) :
    ((L:ℝ)+1)*fee ≤ flowCost w cols := by
  let R := ((L:ℝ)+1)*fee
  have cap : R ≤ distance gate w R n := by
    apply le_csInf (nonempty ..)
    rintro v (rfl|⟨p,walk,rfl⟩)
    · exact le_rfl
    · exact first_crossing_price large reject hw localBound walk
  exact cap.trans (distance_le_flow (w:=w) (R:=R) hw (by dsimp [R]; positivity) cols valid bd)

theorem first_crossing_flow {gate : ℕ → Prop} {L n : ℕ}
    (large : 64 ≤ n) (reject : rejecting gate L n) (a : ℝ) (ha : 0 ≤ a)
    {N : ℕ} (cols : Fin N → Column)
    (valid : ∀ i, pricedEdge gate (cols i).src (cols i).dst (cols i).input)
    (bd : divergence cols=Finsupp.single n 1-Finsupp.single 1 1) :
    ((L:ℝ)+1)*((n:ℝ)/576)^a ≤ flowCost (fun b : ℕ => (b:ℝ)^a) cols := by
  apply crossing_flow_of_price large reject (fun b => Real.rpow_nonneg (Nat.cast_nonneg b) a)
    (by positivity) _ cols valid bd
  intro b bound
  apply Real.rpow_le_rpow (by positivity) _ ha
  have c : (n:ℝ) ≤ 576*(b:ℝ) := by exact_mod_cast bound
  linarith

/-- Positive lower share in the counting formulation yields witnesses
beyond every cutoff, including the cutoff in a putative big-O estimate. -/
theorem share_cofinal {D : ℕ} {P : ℕ → Prop} (share : LowerShare D P) (N : ℕ) :
    ∃ n ≥ N, P n := by
  classical
  by_contra! empty
  obtain ⟨A,proportion⟩ := share 2
  let X := max A (2*D*N+1)
  have counted := proportion X (le_max_left ..)
  have incl : starts P X ⊆ Finset.range N := by
    intro n mem
    have good := (mem_starts.mp mem).2
    exact Finset.mem_range.mpr (by by_contra! large;exact empty n large good)
  have cap : (starts P X).card ≤ N :=
    (Finset.card_le_card incl).trans_eq (Finset.card_range N)
  have enough := le_max_right A (2*D*N+1)
  have scale := Nat.mul_le_mul_left (2*D) cap
  change (2-1)*X ≤ 2*D*(starts P X).card at counted
  norm_num at counted
  change 2*D*N+1 ≤ X at enough
  omega

/-- The literal sparse parents have proved absolute density zero.
The set of starts with costly signed real flows has positive lower density
for every fixed power and multiplier. -/
theorem sparse_flow_obstruction
    (a M : ℝ) (ha : 0 ≤ a) : ∃ L : ℕ, LowerShare (6^L) (fun n =>
      ∀ (N : ℕ) (cols : Fin N → Column),
      (∀ i, pricedEdge TriplingMersenneSupport.S (cols i).src (cols i).dst (cols i).input) →
      divergence cols=Finsupp.single n 1-Finsupp.single 1 1 →
      M*(n:ℝ)^a < flowCost (fun b : ℕ => (b:ℝ)^a) cols) := by
  obtain ⟨L,price⟩ := choose_cap a M
  refine ⟨L,(positive_lower_share literal_null L).eventually_mono (C:=64) ?_⟩
  intro n hn reject N cols valid bd
  exact (price n hn).trans_le (first_crossing_flow hn reject a ha cols valid bd)

/-- There is no eventually uniform O(n^a) finite-chain solution of the
literal divergence equations, even with every sparse gate available. -/
theorem no_uniform_power_flow (a : ℝ) (ha : 0 ≤ a) :
    ¬∃ (M : ℝ) (A : ℕ), ∀ n ≥ A, ∃ (N : ℕ) (cols : Fin N → Column),
      (∀ i, pricedEdge TriplingMersenneSupport.S (cols i).src (cols i).dst (cols i).input) ∧
      divergence cols=Finsupp.single n 1-Finsupp.single 1 1 ∧
      flowCost (fun b : ℕ => (b:ℝ)^a) cols ≤ M*(n:ℝ)^a := by
  rintro ⟨M,A,h⟩
  obtain ⟨L,share⟩ := sparse_flow_obstruction a M ha
  obtain ⟨n,large,expensive⟩ := share_cofinal share A
  obtain ⟨N,cols,valid,bd,cheap⟩ := h n large
  exact (not_lt_of_ge cheap) (expensive N cols valid bd)

/-- An ordinary-step bound and a nondecreasing positive weight already
force the doubling control used by the signed finite-flow obstruction. -/
theorem nondecreasing_flow_obstruction
    {w : ℕ → ℝ} (positive : ∀ b, 0 < w b) (mono : Monotone w)
    {C : ℝ} (stepBound : ∀ b, w (shortcutStep b) ≤ C*w b) (M : ℝ) :
    ∃ L : ℕ, LowerShare (6^L) (fun n => ∀ (N : ℕ) (cols : Fin N → Column),
      (∀ i, pricedEdge TriplingMersenneSupport.S (cols i).src (cols i).dst (cols i).input) →
      divergence cols=Finsupp.single n 1-Finsupp.single 1 1 →
      M*w n < flowCost w cols) := by
  have cPositive : 0<C := by
    have h := (positive (shortcutStep 1)).trans_le (stepBound 1)
    exact pos_of_mul_pos_left h (positive 1).le
  let D := (C^2)^10
  have dpos : 0<D := by dsimp [D];positivity
  obtain ⟨L,high⟩ := exists_nat_gt (M*D)
  refine ⟨L,(positive_lower_share literal_null L).eventually_mono (C:=5760) ?_⟩
  intro n hn reject N cols valid bd
  have localBound (b : ℕ) (near : n ≤ 576*b) : w n / D ≤ w b :=
    (div_le_iff₀ dpos).mpr (by simpa [D,mul_comm] using ten_doublings mono cPositive.le stepBound hn near)
  have bound := crossing_flow_of_price (by omega : 64 ≤ n) reject (fun b => (positive b).le)
    (div_nonneg (positive n).le dpos.le) localBound cols valid bd
  apply lt_of_lt_of_le _ bound
  rw [←mul_div_assoc,lt_div_iff₀ dpos]
  have gap : M*D < (L:ℝ)+1 := by linarith
  have strict := mul_lt_mul_of_pos_right gap (positive n)
  linarith only [strict,show M * w n * D = M * D * w n by ring]

end CollatzConjecture.SparseGateFlowCost
