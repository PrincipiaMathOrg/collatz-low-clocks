import Collatz.Community.Ledger.BoundedPivotWitnesses

/-! Theorem A of n-70aa2fc0aa (peeling selection).
For any increasing list of true sparse pivots there are distinct component
minima `m j > 1` and usable requests `c j` with `OnPath (c j) (p j)` and
`m j < 4 * B (p j)`, with the identity assignment. Every clause of
`BoundedPivotWitnesses.Witnesses` holds except that requests may repeat.

Proof: peeling. Keep a finite set `Y` of remaining pivots and work in the
classes of ordinary steps plus every true pivot outside `Y`. Take the class
with the largest minimum among classes meeting an endpoint of `Y`. The usable
descent of that minimum leaves the class through a forced pivot, which must
lie in `Y` and touch the class; this gives `m < 4 B`. Remove that pivot: every
class still meeting `Y` then has a strictly smaller minimum. -/

namespace CollatzConjecture.PeelingPivotSelection

open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open BoundedPivotWitnesses
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open Relation

/-- Ordinary steps plus every true pivot outside `Y`. -/
def PeelMove (Y : Finset ℕ) : ℕ → ℕ → Prop :=
  Move B (fun i => SparsePivot i ∧ i ∉ Y)

/-- The classes of `PeelMove Y`. -/
def PeelCls (Y : Finset ℕ) (x y : ℕ) : Prop := EqvGen (PeelMove Y) x y

/-- The two endpoints of pivot `q`. -/
def PeelEnd (q x : ℕ) : Prop := x = B q ∨ x = 9 * B q - 1

/-- `a` is the least positive member of the class of `x`. -/
def PeelMin (Y : Finset ℕ) (a x : ℕ) : Prop :=
  0 < a ∧ PeelCls Y a x ∧ ∀ z, 0 < z → PeelCls Y z x → a ≤ z

/-- Every endpoint of a remaining pivot has a positive representative below `b`. -/
def PeelReach (Y : Finset ℕ) (b : ℕ) : Prop :=
  ∀ q ∈ Y, ∀ x, PeelEnd q x → ∃ z, 0 < z ∧ z < b ∧ PeelCls Y z x

theorem peel_equiv (Y : Finset ℕ) : Equivalence (PeelCls Y) := EqvGen.is_equivalence _

theorem peel_step (Y : Finset ℕ) (x : ℕ) : PeelCls Y x (shortcutStep x) :=
  .rel _ _ (Or.inl rfl)

theorem peel_iterate (Y : Finset ℕ) (i x : ℕ) : PeelCls Y x (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => exact (peel_equiv Y).refl x
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (peel_equiv Y).trans (peel_step Y x) (ih _)

theorem peel_of_joined (Y : Finset ℕ) {x y : ℕ}
    (h : OneFamilyComponentMinimum.Joined x y) : PeelCls Y x y := by
  obtain ⟨i, j, e⟩ := h
  have a := peel_iterate Y i x
  have b := peel_iterate Y j y
  rw [e] at a
  exact (peel_equiv Y).trans a ((peel_equiv Y).symm b)

theorem peel_mono {Y Z : Finset ℕ} (h : Z ⊆ Y) {x y : ℕ} (e : PeelCls Y x y) :
    PeelCls Z x y := by
  apply EqvGen.mono _ _ _ e
  intro a b r
  rcases r with s | ⟨i, ⟨pi, ni⟩, rfl, rfl⟩
  · exact Or.inl s
  · exact Or.inr ⟨i, ⟨pi, fun hm => ni (h hm)⟩, rfl, rfl⟩

theorem peel_upper (Y : Finset ℕ) (q : ℕ) :
    PeelCls Y (4 * B q - 1) (9 * B q - 1) := by
  have pos : 0 < B q := by unfold B; omega
  rw [← upper_rep pos]
  exact peel_iterate Y 2 _

theorem peel_exists_min {Y : Finset ℕ} {x : ℕ} (h : ∃ z, 0 < z ∧ PeelCls Y z x) :
    ∃ a, PeelMin Y a x := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun z pz hz => Nat.find_min' h ⟨pz, hz⟩⟩

/-- A true pivot in `Y` separates its endpoints even with every other true
pivot outside `Y` allowed. -/
theorem peel_separated {Y : Finset ℕ} {q : ℕ} (hq : q ∈ Y) (sp : SparsePivot q) :
    ¬PeelCls Y (B q) (9 * B q - 1) := by
  intro h
  obtain ⟨s, hs, hb⟩ := support h
  have e : ({q} : Finset ℕ) = s :=
    unique_support (by simpa using sp) (fun i hi => (hs i hi).1)
      (fun _ _ => by rw [Finset.sum_singleton]) hb
  exact (hs q (e ▸ Finset.mem_singleton_self q)).2 hq

/-- Once `q` is removed from `Y`, its endpoints are joined. -/
theorem peel_ends {Y : Finset ℕ} {q : ℕ} (sp : SparsePivot q) {u v : ℕ}
    (hu : PeelEnd q u) (hv : PeelEnd q v) : PeelCls (Y.erase q) u v := by
  have ev := peel_equiv (Y.erase q)
  have e : PeelCls (Y.erase q) (B q) (9 * B q - 1) :=
    .rel _ _ (Or.inr ⟨q, ⟨sp, Finset.notMem_erase q Y⟩, rfl, rfl⟩)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ev.refl _
  · exact e
  · exact ev.symm e
  · exact ev.refl _

/-- The class indicator of `m`. -/
noncomputable def peelInd (Y : Finset ℕ) (m a : ℕ) : ZMod 2 := by
  classical
  exact if PeelCls Y a m then 1 else 0

theorem peelInd_congr {Y : Finset ℕ} {m a a' : ℕ} (h : PeelCls Y a a') :
    peelInd Y m a = peelInd Y m a' := by
  classical
  have ev := peel_equiv Y
  unfold peelInd
  exact if_congr ⟨fun x => ev.trans (ev.symm h) x, fun x => ev.trans h x⟩ rfl rfl

/-- One peeling step: the largest class minimum crosses a remaining pivot
touching its class, within that pivot's height budget. -/
theorem peel : ∀ Y : Finset ℕ, (∀ q ∈ Y, SparsePivot q) → ∀ b, PeelReach Y b →
    ∃ m c : ℕ → ℕ, Set.InjOn m Y ∧ ∀ q ∈ Y, 1 < m q ∧ m q < b ∧
      ComponentMin (m q) ∧ Usable (m q) (c q) ∧ OnPath (c q) q ∧ m q < 4 * B q := by
  intro Y
  induction Y using Finset.strongInduction with
  | H Y ih =>
  classical
  intro hY b reach
  rcases Finset.eq_empty_or_nonempty Y with rfl | ⟨q0, hq0⟩
  · exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  have ev := peel_equiv Y
  -- every endpoint has a class minimum below b
  have minOf {q x} (hq : q ∈ Y) (hx : PeelEnd q x) : ∃ a, PeelMin Y a x ∧ a < b := by
    obtain ⟨z, pz, zb, hz⟩ := reach q hq x hx
    obtain ⟨a, ha⟩ := peel_exists_min ⟨z, pz, hz⟩
    exact ⟨a, ha, lt_of_le_of_lt (ha.2.2 z pz hz) zb⟩
  let Good : ℕ → Prop := fun a => ∃ q ∈ Y, ∃ x, PeelEnd q x ∧ PeelMin Y a x
  have goodLt {a} (g : Good a) : a < b := by
    obtain ⟨q, hq, x, hx, ha⟩ := g
    obtain ⟨a', ha', lt⟩ := minOf hq hx
    have : a = a' := le_antisymm (ha.2.2 a' ha'.1 ha'.2.1) (ha'.2.2 a ha.1 ha.2.1)
    omega
  obtain ⟨a0, h0, _⟩ := minOf hq0 (Or.inl rfl)
  have g0 : Good a0 := ⟨q0, hq0, _, Or.inl rfl, h0⟩
  let m := Nat.findGreatest Good b
  have gm : Good m := Nat.findGreatest_spec (goodLt g0).le g0
  have maxm {a} (g : Good a) : a ≤ m := Nat.le_findGreatest (goodLt g).le g
  have mb : m < b := goodLt gm
  obtain ⟨q1, hq1, x1, e1, mn1⟩ := gm
  -- m > 1: otherwise both endpoints of q0 have minimum 1
  have gt : 1 < m := by
    by_contra le
    have one {x} (hx : PeelEnd q0 x) : PeelCls Y 1 x := by
      obtain ⟨a, ha, _⟩ := minOf hq0 hx
      have : a ≤ m := maxm ⟨q0, hq0, x, hx, ha⟩
      have : a = 1 := by have := ha.1; omega
      exact this ▸ ha.2.1
    exact peel_separated hq0 (hY q0 hq0)
      (ev.trans (ev.symm (one (Or.inl rfl))) (one (Or.inr rfl)))
  have below {y} (py : 0 < y) (hy : PeelCls Y y m) : m ≤ y :=
    mn1.2.2 y py (ev.trans hy mn1.2.1)
  have cmin : ComponentMin m := fun y py hj => below py (ev.symm (peel_of_joined Y hj))
  -- the usable descent of m
  obtain ⟨y, py, ylt, s, hs, hb⟩ := usable_path gt
  let F := peelInd Y m
  have hF : ∀ a, F a = F (shortcutStep a) := fun a => peelInd_congr (peel_step Y a)
  have Fm : F m = 1 := by
    change peelInd Y m m = 1
    unfold peelInd
    exact if_pos (ev.refl m)
  have Fy : F y = 0 := by
    change peelInd Y m y = 0
    unfold peelInd
    exact if_neg fun h => absurd (below py h) (by omega)
  have eq := hb F hF
  rw [Fm, Fy, add_zero] at eq
  obtain ⟨c, hcs, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (eq ▸ one_ne_zero : _ ≠ (0 : ZMod 2))
  have uc : Usable m c := hs c hcs
  have sc := (request_bounds cmin uc.1).1
  obtain ⟨s', hs', hb'⟩ := forced_expansion sc
  have eq' := hb' F hF
  change F c + F (9 * c - 1) ≠ 0 at hc
  rw [eq'] at hc
  obtain ⟨j, hjs, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have oj : OnPath c j := hs' j hjs
  have spj : SparsePivot j := oj.1
  have bpos : 0 < B j := by unfold B; omega
  have hjY : j ∈ Y := by
    by_contra jn
    have e : F (B j) = F (9 * B j - 1) :=
      peelInd_congr (.rel _ _ (Or.inr ⟨j, ⟨spj, jn⟩, rfl, rfl⟩))
    exact hj (by rw [e, CharTwo.add_self_eq_zero])
  -- one endpoint of j lies in the class of m, the other does not
  have split : ∃ xin xout, PeelEnd j xin ∧ PeelEnd j xout ∧ PeelCls Y xin m ∧
      ¬PeelCls Y xout m ∧ m < 4 * B j := by
    by_cases hB : PeelCls Y (B j) m
    · refine ⟨B j, 9 * B j - 1, Or.inl rfl, Or.inr rfl, hB, fun hU => hj ?_, ?_⟩
      · change peelInd Y m (B j) + peelInd Y m (9 * B j - 1) = 0
        unfold peelInd
        rw [if_pos hB, if_pos hU, CharTwo.add_self_eq_zero]
      · have := below bpos hB
        omega
    · have hU : PeelCls Y (9 * B j - 1) m := by
        by_contra hU
        apply hj
        change peelInd Y m (B j) + peelInd Y m (9 * B j - 1) = 0
        unfold peelInd
        rw [if_neg hB, if_neg hU, add_zero]
      refine ⟨9 * B j - 1, B j, Or.inr rfl, Or.inl rfl, hU, hB, ?_⟩
      have := below (by omega) (ev.trans (peel_upper Y j) hU)
      omega
  obtain ⟨xin, xout, ein, eout, cin, cout, budget⟩ := split
  -- after removing j, every endpoint of a remaining pivot reaches below m
  have reach' : PeelReach (Y.erase j) m := by
    intro q hq x hx
    have hqY := Finset.mem_of_mem_erase hq
    obtain ⟨a, ha, _⟩ := minOf hqY hx
    have am : a ≤ m := maxm ⟨q, hqY, x, hx, ha⟩
    rcases lt_or_eq_of_le am with lt | eqa
    · exact ⟨a, ha.1, lt, peel_mono (Finset.erase_subset j Y) ha.2.1⟩
    · obtain ⟨a', ha', _⟩ := minOf hjY eout
      have am' : a' ≤ m := maxm ⟨j, hjY, xout, eout, ha'⟩
      have ne : a' ≠ m := by
        intro e
        have h2 : PeelCls Y m xout := by rw [← e]; exact ha'.2.1
        exact cout (ev.symm h2)
      have hx' : PeelCls Y m x := by rw [← eqa]; exact ha.2.1
      refine ⟨a', ha'.1, lt_of_le_of_ne am' ne, ?_⟩
      have ev' := peel_equiv (Y.erase j)
      have mono := @peel_mono Y (Y.erase j) (Finset.erase_subset j Y)
      exact ev'.trans (mono ha'.2.1) (ev'.trans (peel_ends spj eout ein)
        (ev'.trans (mono cin) (mono hx')))
  have hY' : ∀ q ∈ Y.erase j, SparsePivot q := fun q hq => hY q (Finset.mem_of_mem_erase hq)
  obtain ⟨m', c', inj', h'⟩ := ih (Y.erase j) (Finset.erase_ssubset hjY) hY' m reach'
  refine ⟨fun q => if q = j then m else m' q, fun q => if q = j then c else c' q, ?_, ?_⟩
  · intro u hu v hv e
    simp only at e
    by_cases uj : u = j <;> by_cases vj : v = j
    · rw [uj, vj]
    · rw [if_pos uj, if_neg vj] at e
      have := (h' v (Finset.mem_erase.mpr ⟨vj, hv⟩)).2.1
      omega
    · rw [if_neg uj, if_pos vj] at e
      have := (h' u (Finset.mem_erase.mpr ⟨uj, hu⟩)).2.1
      omega
    · rw [if_neg uj, if_neg vj] at e
      exact inj' (Finset.mem_erase.mpr ⟨uj, hu⟩) (Finset.mem_erase.mpr ⟨vj, hv⟩) e
  · intro q hq
    by_cases qj : q = j
    · subst qj
      simp only [if_true]
      exact ⟨gt, mb, cmin, uc, oj, budget⟩
    · simp only [if_neg qj]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h' q (Finset.mem_erase.mpr ⟨qj, hq⟩)
      exact ⟨a1, by omega, a3, a4, a5, a6⟩

variable {n : ℕ}

/-- Theorem A (the part's target): distinct minima, identity assignment,
no budget exception. -/
theorem peeling_selection (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, Function.Injective m ∧ ∀ j, 1 < m j ∧ ComponentMin (m j) ∧
      Usable (m j) (c j) ∧ OnPath (c j) (p j) ∧ m j < 4 * B (p j) := by
  classical
  let Y := Finset.univ.image p
  have mem (j : Fin n) : p j ∈ Y := Finset.mem_image_of_mem p (Finset.mem_univ j)
  have hY : ∀ q ∈ Y, SparsePivot q := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact hp j
  have reach : PeelReach Y (4 * ∑ q ∈ Y, B q) := by
    intro q hq x hx
    have le : B q ≤ ∑ q ∈ Y, B q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
    have pos : 0 < B q := by unfold B; omega
    rcases hx with rfl | rfl
    · exact ⟨B q, pos, by omega, (peel_equiv Y).refl _⟩
    · exact ⟨4 * B q - 1, by omega, by omega, peel_upper Y q⟩
  obtain ⟨m, c, inj, h⟩ := peel Y hY _ reach
  refine ⟨fun j => m (p j), fun j => c (p j), ?_, fun j => ?_⟩
  · intro i j e
    exact ord.injective (inj (mem i) (mem j) e)
  · obtain ⟨a, -, d, e, f, g⟩ := h (p j) (mem j)
    exact ⟨a, d, e, f, g⟩

/-- `Witnesses` of `BoundedPivotWitnesses.prescribed_pivots` without
`distinct_requests`: two minima may issue the same request. -/
structure WitnessesShared (p m c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop where
  distinct_minima : Function.Injective m
  heights : ∀ j, 1 < m j ∧ ComponentMin (m j) ∧ m j < 4 * B (p j)
  usable : ∀ j, Usable (m j) (c j)
  forced : ∀ j, OnPath (c j) (p (σ j))
  local_issuer : ∀ j, LocalIssuer (p (σ j)) (c j)
  prices : ∀ j, m j < 4 * c j ∧ c j < 196609 * m j ∧
    B (p (σ j)) ≤ c j ∧ c j < 196609 * (4 * B (p (σ j)) - 1)
  cross : ∀ i j, c i = B (p j) → σ i = j

/-- Adding request distinctness gives back the original `Witnesses`. -/
theorem WitnessesShared.toWitnesses {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : WitnessesShared p m c σ) (ic : Function.Injective c) : Witnesses p m c σ :=
  ⟨w.distinct_minima, ic, w.heights, w.usable, w.forced, w.local_issuer, w.prices, w.cross⟩

/-- Theorem A in the terms of `Witnesses`: with the identity permutation
every clause holds, with no budget exception, except that requests may repeat.
Each minimum is its own local issuer. -/
theorem prescribed_shared (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, WitnessesShared p m c (Equiv.refl (Fin n)) := by
  obtain ⟨m, c, inj, h⟩ := peeling_selection p ord hp
  refine ⟨m, c, ⟨inj, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.2.2⟩,
    fun j => (h j).2.2.1, fun j => (h j).2.2.2.1, fun j => ?_, fun j => ?_, ?_⟩⟩
  · obtain ⟨gt, mn, uc, _, lt⟩ := h j
    exact ⟨m j, gt, mn, lt, uc⟩
  · obtain ⟨_, mn, uc, oj, lt⟩ := h j
    have hi := (request_bounds mn uc.1).2
    have lo := oj.2.1
    change m j < 4 * c j ∧ c j < 196609 * m j ∧ B (p j) ≤ c j ∧ c j < 196609 * (4 * B (p j) - 1)
    exact ⟨uc.2.1, hi, lo, by omega⟩
  · intro i j e
    have path := (h i).2.2.2.1
    rw [e] at path
    exact ord.injective (self_only (hp j) path).symm

/-- The budget is never violated: no `Witnesses.collision` case arises. -/
theorem prescribed_shared_no_exception {p m c : Fin n → ℕ}
    (w : WitnessesShared p m c (Equiv.refl (Fin n))) (j : Fin n) :
    m j < 4 * B (p j) := (w.heights j).2.2

#print axioms peeling_selection
#print axioms prescribed_shared

end CollatzConjecture.PeelingPivotSelection
