import Collatz.Ledger.PowerMidpointDepth
import Collatz.Ledger.PowerMidpointMass
import Collatz.Ledger.PhysicalOddCountLower

/-!
# A finite record test for each odd-step budget

Every dyadic ancestor of [i,i+1] has two successful ends at the same
budget. Only the first available budget is used for this interval.
A midpoint which is already covered at that price is omitted.
-/
namespace CollatzConjecture.PowerMidpointRecord
open PowerMidpointDepth (depth Covers odd_mono)
open PowerBoundaryQuartet (halves)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 72000000
set_option maxRecDepth 45000

variable {k l i n r h t : ℕ}

def Within (k n : ℕ) :=
  ∃ t, shortcutStep^[t] n=1 ∧ shortcutOddCount t n ≤ k

def Ready (k i : ℕ) :=
  0 < i ∧ ∀ r, 0 < i/2^r → Within k (i/2^r) ∧ Within k (i/2^r+1)

def First (k i : ℕ) :=
  Ready k i ∧ ∀ j < k, ¬Ready j i

def Test (k i : ℕ) :=
  First k i ∧ ¬Within k (2*i+1)

theorem Within.valid (h : Within k n) : ReachesOne n := by
  obtain ⟨t,e,_⟩:=h
  exact (reachesOne_iff_shortcut _).mpr ⟨t,e⟩

theorem Within.extend (h : Within k n) (w : k ≤ l) : Within l n := by
  obtain ⟨t,e,a⟩:=h
  exact ⟨t,e,a.trans w⟩

theorem Within.clock (w : Within k n) (p : n ≤ 2^h) :
    ∃ t ≤ h+2*k, shortcutStep^[t] n=1 ∧ shortcutOddCount t n ≤ k := by
  obtain ⟨t,e,a⟩:=w
  have q:=shortcut_height_mul_two_pow_le_start_mul_four_pow_oddCount n t
  rw [e,one_mul] at q
  have b : 2^t ≤ 2^(h+2*k) := by
    rw [pow_add,pow_mul]
    exact q.trans (Nat.mul_le_mul p (Nat.pow_le_pow_right (by decide) a))
  exact ⟨t,(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp b,e,a⟩

theorem Within.initial (w : Within k n) (p : 2^h ≤ n) : shortcutOddCount h n ≤ k := by
  obtain ⟨t,e,a⟩:=w
  have r:=shortcutSlope_mul_le_shortcutIterate t n
  rw [e,mul_one] at r
  have z : 2^h ≤ 2^t :=
    p.trans ((Nat.le_mul_of_pos_left n (shortcutSlope_pos t n)).trans r)
  exact (odd_mono ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp z)).trans a

theorem Ready.ends (w : Ready k i) : Within k i ∧ Within k (i+1) := by
  simpa using w.2 0 (by simpa using w.1)

theorem covers (w : Ready k i) (p : 2^h ≤ i) : Covers i h k := by
  refine ⟨w.ends.1.initial p,?_⟩
  intro r t e
  have a : 2^t ≤ i/2^r := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,←pow_add,e]
    exact p
  exact (w.2 r (lt_of_lt_of_le (by positivity) a)).2.initial (by omega)

theorem size (w : Ready k i) : i < 2^depth k := by
  by_contra! q
  exact (lt_irrefl _ (PowerMidpointDepth.bound (covers w q)))

theorem finite (k : ℕ) : Set.Finite {i | Test k i} := by
  apply (Set.finite_Iio (2^depth k)).subset
  exact fun _ h => size h.1.1

theorem unique (a : First k i) (b : First l i) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (b.2 _ h a.1)
  · exact h
  exact False.elim (a.2 _ h b.1)

theorem common (p : ∀ n, 0 < n → n ≤ i → ReachesOne n) :
    ∃ k, ∀ n, 0 < n → n ≤ i → Within k n := by
  induction i with
  | zero => exact ⟨0,fun _ _ _ => by omega⟩
  | succ i ih =>
    obtain ⟨k,t⟩:=ih (fun n a b => p n a (by omega))
    obtain ⟨j,e⟩:=(reachesOne_iff_shortcut _).mp (p (i+1) (by omega) le_rfl)
    refine ⟨k+shortcutOddCount j (i+1),?_⟩
    intro n a b
    by_cases u : n=i+1
    · subst n
      exact ⟨j,e,by omega⟩
    exact (t n a (by omega)).extend (by omega)

theorem available (p : 0 < i) (u : ∀ n, 0 < n → n ≤ i+1 → ReachesOne n) :
    ∃ k, First k i := by
  classical
  obtain ⟨l,e⟩:=common u
  have r : Ready l i := by
    refine ⟨p,?_⟩
    intro j a
    have:=Nat.div_le_self i (2^j)
    exact ⟨e _ a (by omega),e _ (by omega) (by omega)⟩
  have a : ∃ k, Ready k i := ⟨l,r⟩
  exact ⟨Nat.find a,Nat.find_spec a,fun _ h => Nat.find_min a h⟩

theorem forced (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ k i, Test k i ∧ ¬ReachesOne (2*i+1) ∧
      (∀ n, 0 < n → n < 2*i+1 → ReachesOne n) := by
  classical
  have s : ∃ n, 0 < n ∧ ¬ReachesOne n := by
    by_contra a
    exact bad (open_steps_of_collatz (fun n p => by
      by_contra v
      exact a ⟨n,p,v⟩))
  let n:=Nat.find s
  obtain ⟨p,f⟩:=(show 0 < n ∧ ¬ReachesOne n from Nat.find_spec s)
  have early : ∀ m, 0 < m → m < n → ReachesOne m := by
    intro m a b
    by_contra v
    exact Nat.find_min s b ⟨a,v⟩
  have ne : n≠1 := by
    intro e
    apply f
    rw [e]
    exact ⟨0,rfl⟩
  have o : n≠2*(n/2) := by
    intro e
    exact f ((show ReachesOne n ↔ ReachesOne (n/2) from
      (congrArg ReachesOne e).to_iff.trans (halves invariant (n/2))).mpr
      (early _ (by omega) (by omega)))
  have e : n=2*(n/2)+1 := by omega
  obtain ⟨k,a⟩:=available (i:=n/2) (by omega) (fun m u w => early m u (by omega))
  have b : ¬ReachesOne (2*(n/2)+1) := by rwa [←e]
  exact ⟨k,n/2,⟨a,fun d => b d.valid⟩,b,fun m u v => early m u (by omega)⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ k i, Test k i → ReachesOne (2*i+1) := by
  constructor
  · exact fun h _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega)
  intro solve
  by_contra bad
  obtain ⟨k,i,a,b,_⟩:=forced bad
  exact b (solve k i a)

theorem later_iff (f : ℕ → ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ k i, Test k i → ¬Within (f k i) (2*i+1) → ReachesOne (2*i+1) := by
  constructor
  · exact fun h _ _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega)
  intro solve
  by_contra bad
  obtain ⟨k,i,a,b,_⟩:=forced bad
  exact b (solve k i a (fun r => b r.valid))

#print axioms Within.valid
#print axioms Within.extend
#print axioms Within.clock
#print axioms Within.initial
#print axioms Ready.ends
#print axioms covers
#print axioms size
#print axioms finite
#print axioms unique
#print axioms common
#print axioms available
#print axioms forced
#print axioms open_steps_iff
#print axioms later_iff
end CollatzConjecture.PowerMidpointRecord
