import Collatz.Community.Ledger.OneFamilyGivenParentGraph

/-! Substitution in an affine certificate preserves the checker and the
original price at the selected member of the ball. In particular a receipt
on a canonical ternary ball can be recentered at its actual given parent. -/

namespace CollatzConjecture.OneFamilyGivenParentRefinement

open OneFamilyTernaryGateReturn
open OneFamilyGivenParentGraph (Form Cert parent lowerMark upperMark)

def refine (t r : ℕ) (x : Form) : Form := (val x t, x.2*r)

private theorem value (x : Form) (t : ℕ) : val x t = x.1+x.2*t := rfl

private theorem uniform_one (x s : ℕ) :
    stepF (x,2*s) = some (shortcutStep x,3^(x%2)*s) := by
  have hw (z : Form) : walk 1 z = stepF z := by
    change (stepF z).bind (walk 0) = stepF z
    cases stepF z <;> rfl
  simpa only [hw, pow_one, Function.iterate_one, OneFamilyGivenParentGraph.oddCount,
    zero_add] using OneFamilyGivenParentGraph.walk_pow 1 x s

private theorem refine_step {x y : Form} (h : stepF x = some y) (t r : ℕ) :
    stepF (refine t r x) = some (refine t r y) := by
  obtain ⟨x,s⟩ := x
  have he : s%2 = 0 := by
    by_contra hn
    change (if s%2 = 0 then
      (if x%2 = 0 then some (x/2,s/2) else some ((3*x+1)/2,3*(s/2)))
      else none) = some y at h
    simp [hn] at h
  have hscale : s = 2*(s/2) := by omega
  have hw : stepF (x,s) = some (shortcutStep x,3^(x%2)*(s/2)) := by
    conv_lhs => rw [hscale]
    exact uniform_one x (s/2)
  have hslope : y.2 = 3^(x%2)*(s/2) :=
    congrArg Prod.snd (Option.some.inj (h.symm.trans hw))
  have hval : shortcutStep (val (x,s) t) = val y t := stepF_sound h t
  have hpar : val (x,s) t % 2 = x%2 := by
    change (x+s*t)%2 = x%2
    rw [Nat.add_mod, Nat.mul_mod s, he, zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  have hs : s*r = 2*(s/2*r) := by
    calc
      _ = (2*(s/2))*r := congrArg (·*r) hscale
      _ = _ := by ring
  change stepF (val (x,s) t,s*r) = some (val y t,y.2*r)
  rw [hs, uniform_one, hval, hpar, hslope, Nat.mul_assoc]

theorem refine_walk {p : ℕ} {x y : Form} (h : walk p x = some y) (t r : ℕ) :
    walk p (refine t r x) = some (refine t r y) := by
  induction p generalizing x with
  | zero =>
    change some x = some y at h
    cases h
    rfl
  | succ p ih =>
    change (stepF x).bind (walk p) = some y at h
    cases hs : stepF x with
    | none => rw [hs] at h; contradiction
    | some z =>
      have hw : walk p z = some y := by simpa only [hs, Option.bind_some] using h
      change (stepF (refine t r x)).bind (walk p) = some (refine t r y)
      rw [refine_step hs t r, Option.bind_some, ih hw]

private theorem refine_lo (t r : ℕ) (j : Form) : refine t r (gateLo j) = gateLo (refine t r j) := by
  change (10+144*j.1+144*j.2*t, (144*j.2)*r) =
    (10+144*(j.1+j.2*t),144*(j.2*r))
  congr 1 <;> ring

private theorem refine_hi (t r : ℕ) (j : Form) : refine t r (gateHi j) = gateHi (refine t r j) := by
  change (89+1296*j.1+1296*j.2*t, (1296*j.2)*r) =
    (89+1296*(j.1+j.2*t),1296*(j.2*r))
  congr 1 <;> ring

private theorem refine_index_lt {j k : Form} (h : j.1<k.1) (hs : j.2≤k.2) (t r : ℕ) :
    (refine t r j).1 < (refine t r k).1 := by
  change j.1+j.2*t<k.1+k.2*t
  have hm := Nat.mul_le_mul_right t hs
  omega

private theorem refine_isPaid {k x : Form} (h : isPaid k x) (t r : ℕ) :
    isPaid (refine t r k) (refine t r x) := by
  obtain ⟨hp,hc,hs⟩ := h
  refine ⟨?_,?_,?_⟩
  · change 0 < x.1+x.2*t
    omega
  · change 196609*(x.1+x.2*t) ≤ 10+144*(k.1+k.2*t)
    calc
      _ = 196609*x.1+(196609*x.2)*t := by ring
      _ ≤ (10+144*k.1)+(144*k.2)*t := Nat.add_le_add hc (Nat.mul_le_mul_right t hs)
      _ = _ := by ring
  · change 196609*(x.2*r) ≤ 144*(k.2*r)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right r hs

def refineMove (t r : ℕ) : Move → Move
  | .fwd p z => .fwd p (refine t r z)
  | .back p z => .back p (refine t r z)
  | .up j => .up (refine t r j)
  | .down j => .down (refine t r j)
  | .paid z => .paid (refine t r z)

-- Definitional views avoid a second ledger owner for lazy checker equations.
private theorem move_view (k x : Form) (m : Move) :
    stepM k x m =
    match m with
    | .fwd p z => if walk p x = some z then some z else none
    | .back p z => if walk p z = some x then some z else none
    | .up j => if x=gateLo j ∧ j.1<k.1 ∧ j.2≤k.2 then some (gateHi j) else none
    | .down j => if x=gateHi j ∧ j.1<k.1 ∧ j.2≤k.2 then some (gateLo j) else none
    | .paid z => if isPaid k x ∧ isPaid k z then some z else none := by
  cases m <;> rfl

theorem refine_move {k x y : Form} {m : Move} (h : stepM k x m = some y) (t r : ℕ) :
    stepM (refine t r k) (refine t r x) (refineMove t r m) = some (refine t r y) := by
  cases m with
  | fwd p z =>
    simp only [move_view] at h
    split at h
    · next hw =>
      cases h
      simp [refineMove, move_view, refine_walk hw t r]
    · contradiction
  | back p z =>
    simp only [move_view] at h
    split at h
    · next hw =>
      cases h
      simp [refineMove, move_view, refine_walk hw t r]
    · contradiction
  | up j =>
    simp only [move_view] at h
    split at h
    · next hg =>
      obtain ⟨hx,hl,hs⟩ := hg
      subst x
      cases h
      have hs' : (refine t r j).2≤(refine t r k).2 := Nat.mul_le_mul_right r hs
      simp [refineMove, move_view, refine_lo, refine_hi, refine_index_lt hl hs t r, hs']
    · contradiction
  | down j =>
    simp only [move_view] at h
    split at h
    · next hg =>
      obtain ⟨hx,hl,hs⟩ := hg
      subst x
      cases h
      have hs' : (refine t r j).2≤(refine t r k).2 := Nat.mul_le_mul_right r hs
      simp [refineMove, move_view, refine_lo, refine_hi, refine_index_lt hl hs t r, hs']
    · contradiction
  | paid z =>
    simp only [move_view] at h
    split at h
    · next hp =>
      cases h
      simp [refineMove, move_view, refine_isPaid hp.1 t r, refine_isPaid hp.2 t r]
    · contradiction

theorem refine_run {k x y : Form} {ms : List Move} (h : run k ms x = some y) (t r : ℕ) :
    run (refine t r k) (ms.map (refineMove t r)) (refine t r x) = some (refine t r y) := by
  induction ms generalizing x with
  | nil =>
    change some x = some y at h
    cases h
    rfl
  | cons m ms ih =>
    change (stepM k x m).bind (run k ms) = some y at h
    cases hs : stepM k x m with
    | none => rw [hs] at h; contradiction
    | some z =>
      have hw : run k ms z = some y := by simpa only [hs, Option.bind_some] using h
      change (stepM (refine t r k) (refine t r x) (refineMove t r m)).bind
        (run (refine t r k) (ms.map (refineMove t r))) = some (refine t r y)
      rw [refine_move hs t r, Option.bind_some, ih hw]

private def GateIndexBelow (a : ℕ) : Move → Prop
  | .up j | .down j => j.1<a
  | _ => True

private theorem kept_gate_index {k x y : Form} {m : Move} (h : stepM k x m = some y) :
    GateIndexBelow k.1 m := by
  cases m with
  | fwd _ _ | back _ _ | paid _ => trivial
  | up j | down j =>
    simp only [move_view] at h
    split at h
    · rename_i hv
      exact hv.2.1
    · contradiction

private theorem run_gate_index {k x y : Form} {ms : List Move} (h : run k ms x = some y) :
    ∀ m ∈ ms, GateIndexBelow k.1 m := by
  induction ms generalizing x with
  | nil => simp
  | cons m ms ih =>
    change (stepM k x m).bind (run k ms) = some y at h
    cases hs : stepM k x m with
    | none => rw [hs] at h; contradiction
    | some z =>
      have hw : run k ms z = some y := by simpa only [hs, Option.bind_some] using h
      intro c hc
      rcases List.mem_cons.mp hc with e | tail
      · subst c
        exact kept_gate_index hs
      · exact ih hw c tail

private theorem specialize_price (B t r : ℕ) (m : Move) :
    NativeTernaryReceipt.moveAffordable B 0 (refineMove t r m) ↔
      NativeTernaryReceipt.moveAffordable B t m := by
  cases m with
  | fwd _ _ | back _ _ | paid _ => rfl
  | up j | down j =>
    change (OneFamilyChainEndToEnd.V (10+144*val (refine t r j) 0) < OneFamilyChainEndToEnd.V B) ↔
      (OneFamilyChainEndToEnd.V (10+144*val j t) < OneFamilyChainEndToEnd.V B)
    have hv : val (refine t r j) 0 = val j t := by
      change val j t+j.2*r*0 = val j t
      simp
    rw [hv]

/-- Recenter a native receipt and refine its radius by any ternary factor. -/
theorem recenter {a : ℕ} (sparse : TriplingMersenneSupport.S (parent a))
    (h : NativeTernaryReceipt.Receipted (parent a)) :
    ∃ d : ℕ, ∀ q : ℕ, Cert a (d+q) (gateLo (a,3^(d+q))) (gateHi (a,3^(d+q))) := by
  obtain ⟨b,d,ms,hb,hcheck,hprices⟩ := h
  have hab : a=b := by change 10+144*a=10+144*b at hb; omega
  subst b
  refine ⟨d, ?_⟩
  intro q
  let k : Form := (a%3^d,3^d)
  let t := a/3^d
  let r := 3^q
  have hk : refine t r k = (a,3^(d+q)) := by
    change (a%3^d+3^d*(a/3^d),3^d*3^q) = _
    rw [Nat.mod_add_div, ← pow_add]
  have hc := refine_run hcheck t r
  change run (refine t r k) (ms.map (refineMove t r)) (refine t r (gateLo k)) =
    some (refine t r (gateHi k)) at hc
  rw [refine_lo, refine_hi, hk] at hc
  refine ⟨ms.map (refineMove t r),?_,hc⟩
  intro m mem
  obtain ⟨m',hm',rfl⟩ := List.mem_map.mp mem
  have lowered : NativeTernaryReceipt.moveAffordable (parent a) 0 (refineMove t r m') :=
    (specialize_price _ _ _ _).mpr (hprices m' hm')
  have smaller := run_gate_index hc (refineMove t r m') (List.mem_map.mpr ⟨m',hm',rfl⟩)
  have hrank : OneFamilyChainEndToEnd.V (parent a) = parent a :=
    TriplingOneFamilySparseRequests.rank_at_sparse sparse
  generalize refineMove t r m' = move at lowered smaller ⊢
  cases move with
  | fwd _ _ | back _ _ | paid _ => trivial
  | up j | down j =>
    change OneFamilyChainEndToEnd.V (10+144*val j 0) < OneFamilyChainEndToEnd.V (parent a) at lowered
    rw [value, Nat.mul_zero, Nat.add_zero, hrank] at lowered
    exact ⟨smaller, lowered⟩

theorem nativeReceipt_iff_path {a : ℕ} (sparse : TriplingMersenneSupport.S (parent a)) :
    NativeTernaryReceipt.Receipted (parent a) ↔
      ∃ J, OneFamilyGivenParentGraph.Path a J (lowerMark a) (upperMark a) := by
  constructor
  · intro hc
    obtain ⟨_, hd⟩ := recenter sparse hc
    exact OneFamilyGivenParentGraph.project_at_some_cap (hd 0)
  · rintro ⟨_, h⟩
    exact OneFamilyGivenParentGraph.nativeReceipt_of_path sparse h

theorem nativeReceipt_iff_folded {a C : ℕ} (sparse : TriplingMersenneSupport.S (parent a))
    (seed : OneFamilyGivenParentGraph.SeedAt a C) :
    NativeTernaryReceipt.Receipted (parent a) ↔
      OneFamilyGivenParentGraph.Path a (OneFamilyGivenParentGraph.foldedCap C)
        (lowerMark a) (upperMark a) := by
  rw [nativeReceipt_iff_path sparse]
  constructor
  · rintro ⟨_,h⟩
    exact OneFamilyGivenParentGraph.path_fold seed h
  · exact fun h => ⟨_,h⟩


/-- The given-parent graph accepts the actual index attached to this parent. -/
def GraphAt (B : ℕ) : Prop :=
  ∃ a, B = parent a ∧ ∃ J, OneFamilyGivenParentGraph.Path a J (lowerMark a) (upperMark a)

def GraphRemaining (B : ℕ) : Prop := ¬ GraphAt B

theorem graphAt_iff_receipted {B : ℕ} (sparse : TriplingMersenneSupport.S B) :
    GraphAt B ↔ NativeTernaryReceipt.Receipted B := by
  constructor
  · rintro ⟨a,rfl,h⟩
    exact (nativeReceipt_iff_path sparse).mpr h
  · rintro ⟨a,d,ms,rfl,hcheck,hprice⟩
    exact ⟨a,rfl,(nativeReceipt_iff_path sparse).mp ⟨a,d,ms,rfl,hcheck,hprice⟩⟩

theorem graphRemaining_iff {B : ℕ} (sparse : TriplingMersenneSupport.S B) :
    GraphRemaining B ↔ NativeTernaryReceipt.Residual B :=
  not_congr (graphAt_iff_receipted sparse)

/-- The graph formulation leaves exactly the native-receipt residual on the
actual sparse support. Neither direction changes the wallet or the callback. -/
theorem global_iff :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn GraphRemaining := by
  apply NativeTernaryReceipt.residual_iff.trans
  constructor
  · intro h P hp B pB hS hR below
    exact h P hp B pB hS ((graphRemaining_iff hS).mp hR) below
  · intro h P hp B pB hS hR below
    exact h P hp B pB hS ((graphRemaining_iff hS).mpr hR) below

#print axioms refine_run
#print axioms recenter
#print axioms nativeReceipt_iff_path
#print axioms nativeReceipt_iff_folded
#print axioms global_iff

end CollatzConjecture.OneFamilyGivenParentRefinement
