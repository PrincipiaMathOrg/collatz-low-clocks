import Collatz.Community.Ledger.Row224Phase22Relay
import Collatz.Community.Ledger.Row224Phase22FixedClock
import Collatz.Community.Ledger.ThreeOriginalPrices

namespace CollatzConjecture.AffinePricedDonorChain

open Row224AffineRelay TriplingNineStackedThree
open private normalize Ray.eval_upper from Collatz.Community.Ledger.Row224Phase22Relay

/-- A checked relay transports any shortcut-invariant predicate between two affine nodes.
Each gate supplies its comparison at the same parameter. -/
theorem walk_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (gates : List Gate) (start finish : Node)
    (connected : walk gates start = some finish)
    (links : ∀ g ∈ gates, 0 < g.centre ∧ (P (g.ray.eval q) ↔ P (9*g.ray.eval q-1))) :
    P (NodeValue start q) ↔ P (NodeValue finish q) := by
  induction gates generalizing start with
  | nil =>
    change some start = some finish at connected
    cases Option.some.inj connected
    exact Iff.rfl
  | cons g gs ih =>
    obtain ⟨positive, link⟩ := links g (by simp)
    have tail := fun h (mem : h ∈ gs) => links h (List.mem_cons_of_mem _ mem)
    rw [← Ray.eval_upper g.ray positive q] at link
    have across := (normalize hp g.ray q).symm.trans (link.trans (normalize hp g.ray.upper q))
    change (if start = g.ray.node then walk gs g.ray.upper.node
      else if start = g.ray.upper.node then walk gs g.ray.node else none) = some finish at connected
    split at connected
    · rename_i eqn
      rw [eqn]
      exact across.trans (ih _ connected tail)
    · split at connected
      · rename_i eqn
        rw [eqn]
        exact across.symm.trans (ih _ connected tail)
      · contradiction

/-- The caller can be any positive affine ray. The rank is supplied by the application. -/
theorem pay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (rank : ℕ → ℕ) (p : Ray) (positive : 0 < p.centre) (q : ℕ) (gates : List Gate)
    (connected : walk gates p.node = some p.upper.node)
    (fees : ∀ g ∈ gates, 0 < g.centre ∧ g.ray.eval q % 9 = 1 ∧
      rank (g.ray.eval q) < rank (p.eval q))
    (below : TriplingAgreementBelowWith rank P (p.eval q)) :
    P (p.eval q) ↔ P (9*p.eval q-1) := by
  rw [← Ray.eval_upper p positive]
  refine (normalize hp p q).trans ((walk_iff hp q gates _ _ connected ?_).trans (normalize hp p.upper q).symm)
  intro g mem
  obtain ⟨pos, adm, cheap⟩ := fees g mem
  exact ⟨pos, below _ (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) adm cheap⟩

def affordable (rate : ℕ) (bound : ℕ → ℕ → ℕ) (p : Ray) (g : Gate) : Bool :=
  let s := g.ray.stride
  let w := bound g.centre s
  decide (0 < g.centre ∧ g.centre % 9 = 1 ∧ 9 ∣ s ∧ 0 < w ∧
    w*g.centre < rate*p.centre ∧ w*s ≤ rate*p.stride)

/-- Two coefficient inequalities certify strict payment on a whole affine progression. -/
theorem pay_checked {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (rank : ℕ → ℕ) (p : Ray) (positive : 0 < p.centre) (rate : ℕ)
    (floor : ∀ q, rate*p.eval q ≤ rank (p.eval q))
    (bound : ℕ → ℕ → ℕ) (spec : ∀ {c s}, 0 < bound c s → ∀ q,
      rank (c+s*q) ≤ bound c s*(c+s*q))
    (gates : List Gate) (fees : gates.all (affordable rate bound p) = true)
    (connected : walk gates p.node = some p.upper.node)
    (q : ℕ) (below : TriplingAgreementBelowWith rank P (p.eval q)) :
    P (p.eval q) ↔ P (9*p.eval q-1) := by
  apply pay hp rank p positive q gates connected _ below
  intro g mem
  have ok := List.all_eq_true.mp fees g mem
  obtain ⟨positive, adm, div, nonzero, intercept, slope⟩ := of_decide_eq_true ok
  let s := g.ray.stride
  let w := bound g.centre s
  refine ⟨positive, ?_, ?_⟩
  · change (g.centre+s*q)%9=1
    rw [Nat.add_mod, adm, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div q)]
  · calc
      rank (g.ray.eval q) ≤ w*(g.centre+s*q) := spec nonzero q
      _ = w*g.centre+(w*s)*q := by ring
      _ < rate*p.centre+(rate*p.stride)*q :=
        Nat.add_lt_add_of_lt_of_le intercept (Nat.mul_le_mul_right q slope)
      _ = rate*p.eval q := by unfold Ray.eval Ray.stride; ring
      _ ≤ rank (p.eval q) := floor q

#print axioms pay_checked

def bottomRay (c s : ℕ) : Prop :=
  (c%288=244 ∧ 288 ∣ s) ∨ (c%144=91 ∧ 144 ∣ s) ∨ (c%288=82 ∧ 288 ∣ s)

instance (c s : ℕ) : Decidable (bottomRay c s) := by unfold bottomRay; infer_instance

def originalBound (c s : ℕ) : ℕ := if bottomRay c s then 1 else 0

theorem original_price {c s : ℕ} (h : bottomRay c s) (q : ℕ) :
    rank (c+s*q) = c+s*q := by
  apply ThreeOriginalPrices.rank_bottom
  rcases h with ⟨res,div⟩ | ⟨res,div⟩ | ⟨res,div⟩
  · exact Or.inl (by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div q),res])
  · exact Or.inr (Or.inl (by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div q),res]))
  · exact Or.inr (Or.inr (by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div q),res]))

theorem original_spec {c s : ℕ} (live : 0 < originalBound c s) (q : ℕ) :
    rank (c+s*q) ≤ originalBound c s*(c+s*q) := by
  unfold originalBound at *
  split at live <;> rename_i h
  · simp [h,original_price h q]
  · contradiction

def parent19 : Ray := ⟨1059061780,24,81⟩
def parent21 : Ray := ⟨1568669716,26,81⟩
def gate19 : Gate := ⟨235347058,25,2⟩
def gate21 : Gate := ⟨348593266,27,2⟩

def CrossHeight (p : Ray) (g : Gate) : Prop :=
  0 < p.centre ∧ bottomRay p.centre p.stride ∧
    affordable 1 originalBound p g = true ∧
    affordable 60831 Row224AffineTariff.bound p g = true ∧
    walk [g] p.node = some p.upper.node

instance (p : Ray) (g : Gate) : Decidable (CrossHeight p g) := by unfold CrossHeight; infer_instance

theorem height_examples : CrossHeight parent19 gate19 ∧ CrossHeight parent21 gate21 := by
  decide +kernel

theorem heights (q : ℕ) :
    let k := 3677297+4718592*q
    let j := 5446769+18874368*q
    parent19.eval q=244+288*k ∧ (56+72*k)%2^20=2^19 ∧
    parent21.eval q=244+288*j ∧ (56+72*j)%2^22=2^21 := by
  dsimp [parent19,parent21,Ray.eval]
  omega

theorem cross_height_pay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {p : Ray} {g : Gate} (h : CrossHeight p g) (q : ℕ) :
    (TriplingAgreementBelowWith rank P (p.eval q) → (P (p.eval q) ↔ P (9*p.eval q-1))) ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (p.eval q) →
      (P (p.eval q) ↔ P (9*p.eval q-1))) := by
  obtain ⟨pos,bot,fee,feeW,connected⟩ := h
  constructor
  · apply pay_checked hp rank p pos 1 _ originalBound original_spec [g] _ connected q
    · intro m
      simpa only [Ray.eval, Ray.stride, Nat.one_mul] using (original_price bot m).symm.le
    · simpa using fee
  · apply pay_checked hp EvenCoverActualParent.W p pos 60831
      (fun m => Row224Phase22WalletObstruction.wallet_floor (p.eval m))
      Row224AffineTariff.bound Row224AffineTariff.bound_spec [g] _ connected q
    simpa using feeW

#print axioms heights
#print axioms height_examples
#print axioms cross_height_pay

end CollatzConjecture.AffinePricedDonorChain
