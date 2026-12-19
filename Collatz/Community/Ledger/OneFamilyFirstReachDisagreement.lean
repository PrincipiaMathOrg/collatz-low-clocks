import Collatz.Community.Ledger.OneFamilyBottleneckPrice
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilyFirstReachDisagreement

open OneFamilyBottleneckPrice (R Path threshold zero_iff critical original_cut)
open OneFamilyChainEndToEnd (V reachesOne_shortcut_invariant)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open TriplingFullHorizonResidual (Residual4 outside_r4_step)

def MinPositivePrice (c : ℕ) : Prop :=
  0 < c ∧ (∃ x, 0 < x ∧ R x = c) ∧ ∀ y, 0 < y → 0 < R y → c ≤ R y

def FirstRetainedDisagreement (c : ℕ) : Prop :=
  0 < c ∧ S c ∧ ¬ Q ReachesOne c ∧
    ∀ d, 0 < d → S d → d < c → Q ReachesOne d

theorem strict_root_iff {c x : ℕ} (least : MinPositivePrice c) (px : 0 < x) :
    Path (c - 1) 1 x ↔ ReachesOne x := by
  constructor
  · intro path
    have upper := (threshold px).mpr path
    apply (zero_iff px).mp
    by_contra nonzero
    have lower := least.2.2 x px (Nat.pos_of_ne_zero nonzero)
    omega
  · intro hit
    apply (threshold px).mp
    rw [(zero_iff px).mpr hit]
    exact Nat.zero_le _

private theorem transfer {c d : ℕ} (least : MinPositivePrice c) (pd : 0 < d) :
    Q (Path (c - 1) 1) d ↔ Q ReachesOne d :=
  iff_congr (strict_root_iff least pd) (strict_root_iff least (by omega : 0 < 9*d-1))

theorem original_step_data {c : ℕ} (least : MinPositivePrice c) :
    S c ∧ V c = c ∧ c % 144 = 10 ∧ TriplingAgreementBelowWith V ReachesOne c ∧
      ¬ Q ReachesOne c ∧ Residual4 c := by
  obtain ⟨x, px, eq⟩ := least.2.1
  have pos : 0 < R x := eq.symm ▸ least.1
  have crit := critical px pos
  have cut := original_cut px pos
  dsimp only at cut
  rw [eq] at crit cut
  have below : TriplingAgreementBelowWith V ReachesOne c :=
    fun d pd adm lt => (transfer least pd).mp (cut.1 d pd adm lt)
  have miss : ¬ Q ReachesOne c := fun yes => cut.2 ((transfer least least.1).mpr yes)
  have residual : Residual4 c := by
    by_contra outside
    exact miss (outside_r4_step ReachesOne reachesOne_shortcut_invariant c least.1
      crit.1 outside below)
  exact ⟨crit.1,crit.2.1,crit.2.2.1,below,miss,residual⟩

private theorem first_of_min {c : ℕ} (least : MinPositivePrice c) :
    FirstRetainedDisagreement c := by
  obtain ⟨support, price, _, below, miss, _⟩ := original_step_data least
  refine ⟨least.1, support, miss, ?_⟩
  intro d pd sd lt
  have profile := TriplingOneFamilySparseRequests.sparse_profile sd
  apply below d pd (by omega)
  rw [price, show V d = d from rank_at_sparse sd]
  exact lt

private theorem exists_min {x : ℕ} (px : 0 < x) (failed : ¬ ReachesOne x) :
    ∃ c, MinPositivePrice c := by
  classical
  have pos := Nat.pos_of_ne_zero (fun eq => failed ((zero_iff px).mp eq))
  let W := fun u : ℕ => 0 < u ∧ ∃ z, 0 < z ∧ R z = u
  have witness : ∃ u, W u := ⟨R x, pos, x, px, rfl⟩
  have here := Nat.find_spec witness
  exact ⟨Nat.find witness, here.1, here.2, fun y py hy =>
    Nat.find_min' witness (show W (R y) from ⟨hy, y, py, rfl⟩)⟩

theorem min_positive_price_iff_first_retained_disagreement {c : ℕ} :
    MinPositivePrice c ↔ FirstRetainedDisagreement c := by
  classical
  refine ⟨first_of_min, ?_⟩
  intro first
  obtain ⟨pc, sc, miss, prev⟩ := first
  have someMin : ∃ r, MinPositivePrice r := by
    by_cases lo : ReachesOne c
    · exact exists_min (by omega : 0 < 9*c-1) (fun hi => miss (iff_of_true lo hi))
    · exact exists_min pc lo
  obtain ⟨r, least⟩ := someMin
  obtain ⟨pr, sr, diff, smaller⟩ := first_of_min least
  have eq : r = c := by
    apply le_antisymm
    · by_contra h
      exact miss (smaller c pc sc (by omega))
    · by_contra h
      exact diff (prev r pr sr (by omega))
  exact eq ▸ least

/-- The finite Boolean row selector in the buyer coordinate k. -/
def guarded (k : ℕ) : Bool :=
  TriplingOneFamilySparseRequests.sparse Nat.size TriplingMersenneSupport.paperRequests (10 + 144*k) &&
    !TriplingFullHorizonResidual.test4 k

theorem guarded_iff (k : ℕ) :
    guarded k = true ↔ S (10 + 144*k) ∧ Residual4 (10 + 144*k) := by
  change (_ && !TriplingFullHorizonResidual.test4 k) = true ↔
    _ = true ∧ TriplingFullHorizonResidual.test4 ((10 + 144*k)/144) = false
  rw [show (10 + 144*k)/144 = k by omega, Bool.and_eq_true]
  cases TriplingFullHorizonResidual.test4 k <;> simp

/-- Number of distinct guarded physical indices from zero through k inclusive. -/
def guardedRank (k : ℕ) : ℕ := ((List.range (k + 1)).filter guarded).length

/-- Signed number of traversals of the distinguished comparison along a path. -/
inductive PriceTrace (c : ℕ) : ℕ → ℕ → ℤ → Prop where
  | ordinary (x : ℕ) : PriceTrace c x (shortcutStep x) 0
  | cheap (d : ℕ) (pd : 0 < d) (adm : d % 9 = 1) (cost : V d < c) :
      PriceTrace c d (9*d-1) 0
  | owner : PriceTrace c c (9*c-1) 1
  | refl (x : ℕ) : PriceTrace c x x 0
  | symm {x y j} : PriceTrace c x y j → PriceTrace c y x (-j)
  | trans {x y z a b} : PriceTrace c x y a → PriceTrace c y z b → PriceTrace c x z (a+b)

theorem trace_of_affordable_path {c x y : ℕ} (least : MinPositivePrice c)
    (path : Path c x y) : ∃ j, PriceTrace c x y j := by
  have profile := (original_step_data least).2.2.1
  induction path with
  | rel a b edge =>
    rcases edge with eq | ⟨pa, adm, cost, eq⟩
    · subst b
      exact ⟨0, .ordinary a⟩
    · subst b
      rcases cost.eq_or_lt with hot | cheap
      · have self : a = c := by
          unfold V TriplingOneFamilySparseRequests.rank at hot
          split at hot
          · exact hot
          · omega
        subst a
        exact ⟨1, .owner⟩
      · exact ⟨0, .cheap a pa adm cheap⟩
  | refl a => exact ⟨0, .refl a⟩
  | symm _ _ _ ih =>
    obtain ⟨j, route⟩ := ih
    exact ⟨-j, .symm route⟩
  | trans _ _ _ _ _ a b =>
    obtain ⟨i, p⟩ := a
    obtain ⟨j, q⟩ := b
    exact ⟨i+j, .trans p q⟩

open Classical in
noncomputable def reachesBit (x : ℕ) : ℤ := if ReachesOne x then 1 else 0

private theorem same_bit {x y : ℕ} (same : ReachesOne x ↔ ReachesOne y) :
    reachesBit x = reachesBit y := by
  by_cases hit : ReachesOne x
  · simp [reachesBit, hit, same.mp hit]
  · have hy : ¬ ReachesOne y := fun h => hit (same.mpr h)
    simp [reachesBit, hit, hy]

theorem signed_price_trace {c x y : ℕ} {j : ℤ} (least : MinPositivePrice c)
    (route : PriceTrace c x y j) :
    reachesBit x - reachesBit y = j * (reachesBit c - reachesBit (9*c-1)) := by
  obtain ⟨_, price, _, below, _, _⟩ := original_step_data least
  induction route with
  | ordinary n => rw [same_bit (reachesOne_shortcut_invariant n)]; simp
  | cheap d pd adm cost =>
    have cash : V d < V c := by rw [price]; exact cost
    have same : Q ReachesOne d := below d pd adm cash
    rw [same_bit same]; simp
  | owner => simp
  | refl n => simp
  | symm _ ih => rw [neg_mul, ← ih]; omega
  | trans _ _ p q => rw [add_mul, ← p, ← q]; omega

open Classical in
noncomputable def signedCoefficient (k : ℕ) : ℤ :=
  let c := 10 + 144*k
  if S c ∧ Residual4 c then
    (if ReachesOne c then (1 : ℤ) else 0) - (if ReachesOne (9*c-1) then 1 else 0)
  else 0

theorem first_signed_coefficient {k : ℕ} (least : MinPositivePrice (10 + 144*k)) :
    (∀ i, i < k → signedCoefficient i = 0) ∧
    ((ReachesOne (10 + 144*k) ∧ ¬ ReachesOne (9*(10 + 144*k)-1) ∧ signedCoefficient k = 1) ∨
     (¬ ReachesOne (10 + 144*k) ∧ ReachesOne (9*(10 + 144*k)-1) ∧ signedCoefficient k = -1)) := by
  classical
  obtain ⟨sc, _, _, _, miss, residual⟩ := original_step_data least
  obtain ⟨_, _, _, prev⟩ := first_of_min least
  constructor
  · intro i lt
    by_cases g : S (10 + 144*i) ∧ Residual4 (10 + 144*i)
    · have equal := prev (10 + 144*i) (by omega) g.1 (by omega)
      by_cases lo : ReachesOne (10 + 144*i)
      · simp [signedCoefficient, g, lo, equal.mp lo]
      · have hi : ¬ ReachesOne (9*(10 + 144*i)-1) := fun hu => lo (equal.mpr hu)
        simp [signedCoefficient, g, lo, hi]
    · simp [signedCoefficient, g]
  · have g := And.intro sc residual
    by_cases lo : ReachesOne (10 + 144*k)
    · have hi : ¬ ReachesOne (9*(10 + 144*k)-1) := fun hu => miss (iff_of_true lo hu)
      exact Or.inl ⟨lo, hi, by simp [signedCoefficient, g, lo, hi]⟩
    · have hi : ReachesOne (9*(10 + 144*k)-1) := by
        by_contra no
        exact miss (iff_of_false lo no)
      exact Or.inr ⟨lo, hi, by simp [signedCoefficient, g, lo, hi]⟩

end CollatzConjecture.OneFamilyFirstReachDisagreement
