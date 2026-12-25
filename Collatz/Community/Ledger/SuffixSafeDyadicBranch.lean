import Collatz.Community.Ledger.SuffixSafeBandReturn

namespace CollatzConjecture.SuffixSafeWallet.DyadicBranch
open BandGate

/-- An even multiple of three has only its two ordinary dyadic neighbors.
Neither arm of a sparse gate is a multiple of three. -/
theorem neighbors {x y m : ℕ} (d : Dart x y) (source : x=2*m) (div : 3 ∣ m) :
    y=m ∨ y=2*(2*m) := by
  cases d with
  | forward c =>
    cases c with
    | ordinary n pos =>
      change n=2*m at source
      change shortcutStep n=m ∨ shortcutStep n=2*(2*m)
      have e : Even n := Nat.even_iff.mpr (by omega)
      rw [shortcutStep,if_pos e]
      omega
    | gate B pos sparse =>
      have profile := TriplingOneFamilySparseRequests.sparse_profile sparse
      change B=2*m at source
      omega
  | backward c =>
    cases c with
    | ordinary n pos =>
      change shortcutStep n=2*m at source
      change n=m ∨ n=2*(2*m)
      by_cases e : Even n
      · rw [shortcutStep,if_pos e] at source
        have rem := Nat.even_iff.mp e
        omega
      · rw [shortcutStep,if_neg e] at source
        have odd : n%2 ≠ 0 := fun h => e (Nat.even_iff.mpr h)
        omega
    | gate B pos sparse =>
      change 9*B-1=2*m at source
      omega

private theorem lower (R : Reachability) {m : ℕ} (pos : 0 < m) (div : 3 ∣ m)
    {x z : ℕ} (p : Walk x z) (safe : p.safe) (sink : z=1) :
    ∀ k : ℕ, x=2^k*m → k+distance R m ≤ p.length := by
  induction p with
  | nil x =>
    intro k eqn
    have nonzero : 0 < (2:ℕ)^k := by positivity
    have grow := Nat.le_mul_of_pos_left m nonzero
    have base := Nat.le_of_dvd pos div
    omega
  | @cons x y z d tail ih =>
    intro k eqn
    cases k with
    | zero =>
      have same : x=m := by simpa using eqn
      subst z
      have xp : 0 < x := same.symm ▸ pos
      have h := distance_le R xp (.cons d tail) safe
      have eqd := congrArg (distance R) same
      change distance R x ≤ tail.length+1 at h
      change 0+distance R m ≤ tail.length+1
      omega
    | succ j =>
      let n := 2^j*m
      have dn : 3 ∣ n := dvd_mul_of_dvd_right div _
      have start : x=2*n := by rw [eqn,pow_succ]; dsimp [n]; ring
      obtain low | high := neighbors d start dn
      · have h := ih safe.2.2 sink j low
        change j+1+distance R m ≤ tail.length+1
        omega
      · have e : y=2^(j+2)*m := by rw [high,pow_add]; dsimp [n]; ring
        have h := ih safe.2.2 sink (j+2) e
        change j+1+distance R m ≤ tail.length+1
        omega

private theorem upper (R : Reachability) {m : ℕ} (pos : 0 < m) (k : ℕ) :
    distance R (2^k*m) ≤ distance R m+k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h := even_lift_distance R (m:=2^j*m) (by positivity)
    have e : 2^(j+1)*m=2*(2^j*m) := by rw [pow_succ]; ring
    rw [e]
    exact h.trans (by omega)

/-- The complete dyadic branch above every positive multiple of three has exact
unit edge costs to the root, for arbitrary exponent and with all sparse gates allowed. -/
theorem distance_pow (R : Reachability) {m : ℕ} (pos : 0 < m) (div : 3 ∣ m) (k : ℕ) :
    distance R (2^k*m)=distance R m+k := by
  have posk : 0 < 2^k*m := by positivity
  obtain ⟨p,safe,len⟩ := minimizing_walk R posk
  have lo := lower R pos div p safe rfl k rfl
  have hi := upper R pos k
  omega

theorem distance_double (R : Reachability) {m : ℕ} (pos : 0 < m) (div : 3 ∣ m) :
    distance R (2*m)=distance R m+1 := by simpa using distance_pow R pos div 1

theorem uniform_iff_coprime_to_three (R : Reachability) (D : ℕ) :
    (∀ m, 0 < m → distance R m ≤ distance R (2*m)+D) ↔
    (∀ m, 0 < m → ¬ 3 ∣ m → distance R m ≤ distance R (2*m)+D) := by
  constructor
  · exact fun h m p _ => h m p
  · intro h m p
    by_cases div : 3 ∣ m
    · rw [distance_double R p div]; omega
    · exact h m p div

end CollatzConjecture.SuffixSafeWallet.DyadicBranch
