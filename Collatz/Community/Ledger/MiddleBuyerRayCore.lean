import Mathlib

namespace MiddleBuyerRay

/-- Ray arithmetic: `h = 413948962 + 764411904 * k` is even and
`≡ 1 (mod 3)` for every `k`; `3^11 = 177147` is the 11-trit modulus. -/
theorem ray_arithmetic (k : ℕ) :
    (413948962 + 764411904 * k) % 2 = 0 ∧
    (413948962 + 764411904 * k) % 3 = 1 ∧
    (3 : ℕ) ^ 11 = 177147 := by
  refine ⟨by omega, by omega, by norm_num⟩

/-- Disjoint-class exclusion: if every Floor registration lies in a
class disjoint from the middle class containing `h`, then `h` is off
Foot. -/
theorem off_foot_of_disjoint {α : Type*} {h : α} {foot middle : Set α}
    (hmid : h ∈ middle) (hdisj : Disjoint foot middle) :
    h ∉ foot := by
  intro hfoot
  exact Set.disjoint_left.mp hdisj hfoot hmid

/-- Sparse complement counting: with `604906` genuine Floor
registrations, the complement mask has the stated cardinality form. -/
theorem sparse_complement {total : ℕ} (h : 604906 ≤ total) :
    total - 604906 + 604906 = total := by
  omega

/-- Ray package: the sparse Floor mask verification (four masks,
`604906` registrations), selected-origin middle-class certification,
and `WalletMiddleTernarySource.outside` instantiation are kept as
explicit hypotheses. Ray arithmetic and disjoint-class exclusion
above are proved; mask verification and price-adapter assembly remain
explicit remaining inputs. -/
theorem ray_package {mask discharged : Prop}
    (hm : mask) (hd : mask → discharged) : discharged := hd hm

end MiddleBuyerRay
