import Collatz.Community.Ledger.SuffixSafeBand10897
import Collatz.Community.Ledger.SuffixSafeCone10897Lower

/-! At 10897 the doubling defect is exactly three and forces the endpoint multiplier nine.
The distance and weight statements use the existing Reachability hypothesis. This finite
obstruction supplies a necessary condition for the uniform bound under investigation. -/

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates

/-- The published attaining walks and universal length lower bounds give minimum safe lengths. -/
theorem exact_distances (R : Reachability) : distance R 10897=100 ∧ distance R 21794=97 := by
  obtain ⟨a,b⟩:=Band10897.bounds R
  obtain ⟨p,ps,plen⟩:=minimizing_walk R (n:=10897) (by decide)
  obtain ⟨q,qs,qlen⟩:=minimizing_walk R (n:=21794) (by decide)
  have pc : p.allBelow 2142448273 := p.allBelow_of_safe ps
  have qc : q.allBelow 4284896546 := q.allBelow_of_safe qs
  have lo:=original_source p pc
  have hi:=larger_cap q qc
  omega

theorem uniform_defect_at_least_three (R : Reachability) {D : ℕ}
    (uniform : ∀ m, 0 < m → distance R m ≤ distance R (2*m)+D) : 3 ≤ D := by
  have h:=uniform 10897 (by decide)
  change distance R 10897 ≤ distance R 21794+D at h
  obtain ⟨a,b⟩:=exact_distances R
  omega

/-- The endpoint weight sum of this ordinary even column is exactly nine times its input weight. -/
theorem weight_ratio (R : Reachability) :
    weight R 21794 + weight R 10897 = 9 * weight R 21794 := by
  obtain ⟨a,b⟩:=exact_distances R
  unfold weight
  rw [a,b]
  decide


theorem every_minimizer_hits_band (R : Reachability) (p : Walk 21794 1)
    (safe : p.safe) (minimal : p.length=distance R 21794) :
    ∃ (u v : ℕ) (firstWalk : Walk 21794 u) (dart : Dart u v) (tail : Walk v 1),
      p=BandGate.join firstWalk (.cons dart tail) ∧
      (∃ (B : ℕ) (pos : 0<B) (sparse : TriplingMersenneSupport.S B),
        dart.col=.gate B pos sparse) ∧
      2142448273 ≤ dart.col.price ∧ dart.col.price < 4284896546 ∧
      firstWalk.allBelow 2142448273 ∧ BandGate.verticesAbove 10897 firstWalk := by
  obtain ⟨a,b⟩:=exact_distances R
  apply BandGate.defect_band_gate R (m:=10897) (by decide) _ p safe minimal
  change distance R 21794+1 < distance R 10897
  omega

theorem multiplier_at_least_nine (R : Reachability) {C : ℕ}
    (uniform : ∀ m, 0 < m → weight R (2*m)+weight R m ≤ C*weight R (2*m)) : 9 ≤ C := by
  have h:=uniform 10897 (by decide)
  change weight R 21794+weight R 10897 ≤ C*weight R 21794 at h
  rw [weight_ratio R] at h
  by_contra! small
  have pos : 0 < weight R 21794 := Nat.two_pow_pos _
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right small pos)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
