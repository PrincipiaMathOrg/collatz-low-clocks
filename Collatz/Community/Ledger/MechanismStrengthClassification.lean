import Mathlib

/-!
Mechanism strength classification, abstract slice
(lean-c15999331d65, n-9f33e65f23 Theorems 1-3).

(1) The dyadic chain `{a + M*2^k}` (`M >= 1`) is 3-AP-free: a relation
    `x + z = 2*y` on chain points forces all three indices equal, since
    `2^i + 2^l = 2^(j+1)` with `i != l` would put a power of two
    strictly between two consecutive powers of two.
(2) Finite extra data `e : ℕ → β` (`β` finite) is constant on an
    infinite set of indices, so the subchain there is still AP-free.
(3) Fibre-minima transport: if a collision mechanism proves
    `Q h1 → Q h2` for `h1 < h2` in one fibre, then `Q` at a fibre
    minimum gives `Q` on the whole fibre; only fibre-minima remain.
(4) Full-coverage mechanism form: if every `h` follows from `Q` at all
    strictly smaller ranks, strong induction gives `Q` everywhere.

Connection: toward `noDivergentOrbit`/`noNontrivialCycle` via
Remaining/Q(B) at ResidualBuyerRank.rank; prices non-local mechanisms.
This file does NOT establish the concrete Source/Remaining/Q/rank
predicates, donor existence, or either callback.
-/

namespace MechanismStrength

/-- Powers of two: `2^i + 2^l = 2^(j+1)` forces `i = j` and `l = j`. -/
theorem pow_two_add_eq {i j l : ℕ}
    (h : 2 ^ i + 2 ^ l = 2 ^ (j + 1)) : i = j ∧ l = j := by
  have hlt_pow : ∀ {u v : ℕ}, u < v → 2 ^ u < 2 ^ v :=
    fun h => (Nat.pow_lt_pow_iff_right (by norm_num)).mpr h
  have hlt_of_pow : ∀ {u v : ℕ}, 2 ^ u < 2 ^ v → u < v :=
    fun h => (Nat.pow_lt_pow_iff_right (by norm_num)).mp h
  have key : ∀ {u v : ℕ}, u < v → 2 ^ u + 2 ^ v ≠ 2 ^ (j + 1) := by
    intro u v huv heq
    have h1 : 2 ^ v < 2 ^ (j + 1) := by
      rw [← heq]
      have : 0 < 2 ^ u := pow_pos (by norm_num) u
      omega
    have h2 : 2 ^ (j + 1) < 2 ^ (v + 1) := by
      rw [← heq, pow_succ]
      have hlt : 2 ^ u < 2 ^ v := hlt_pow huv
      omega
    have hvj : v < j + 1 := hlt_of_pow h1
    have hjv : j + 1 < v + 1 := hlt_of_pow h2
    omega
  have hil : i = l := by
    rcases lt_trichotomy i l with hlt | heq | hgt
    · exact absurd h (key hlt)
    · exact heq
    · exact absurd (by rw [add_comm] at h; exact h) (key hgt)
  subst hil
  have h2i : 2 ^ (i + 1) = 2 ^ (j + 1) := by
    rw [pow_succ]
    omega
  have hij : i + 1 = j + 1 := by
    rcases lt_trichotomy (i + 1) (j + 1) with hlt | heq | hgt
    · exact absurd h2i (ne_of_lt (hlt_pow hlt))
    · exact heq
    · exact absurd h2i.symm (ne_of_lt (hlt_pow hgt))
  constructor <;> omega

/-- The dyadic chain `a + M*2^k` (`M >= 1`) is 3-AP-free. -/
theorem dyadic_chain_ap_free {a M i j l : ℕ} (hM : 1 ≤ M)
    (h : (a + M * 2 ^ i) + (a + M * 2 ^ l) = 2 * (a + M * 2 ^ j)) :
    i = j ∧ l = j := by
  have hcancel : M * (2 ^ i + 2 ^ l) = M * 2 ^ (j + 1) := by
    rw [pow_succ]
    linear_combination h
  have hpow : 2 ^ i + 2 ^ l = 2 ^ (j + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega) hcancel
  exact pow_two_add_eq hpow

/-- Finite extra data is constant on an infinite index set. -/
theorem finite_data_pigeonhole {β : Type*} [Finite β] (e : ℕ → β) :
    ∃ v : β, {k : ℕ | e k = v}.Infinite := by
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber e
  refine ⟨v, ?_⟩
  have hset : {k : ℕ | e k = v} = e ⁻¹' {v} := by
    ext k
    simp
  rw [hset]
  exact Set.infinite_coe_iff.mp hv

/-- Fibre-minima transport: `Q` at a fibre minimum plus collision
transport `Q h1 → Q h2` (`h1 < h2`, same fibre) gives `Q` on the fibre. -/
theorem fibre_minima_transport {Φ : ℕ → ℕ} {Q : ℕ → Prop}
    (htransport : ∀ h1 h2 : ℕ, h1 < h2 → Φ h1 = Φ h2 → Q h1 → Q h2)
    {hmin : ℕ} (hmin_le : ∀ h : ℕ, Φ h = Φ hmin → hmin ≤ h)
    (hQmin : Q hmin) :
    ∀ h : ℕ, Φ h = Φ hmin → Q h := by
  intro h hh
  rcases eq_or_lt_of_le (hmin_le h hh) with heq | hlt
  · rw [← heq]
    exact hQmin
  · exact htransport hmin h hlt hh.symm hQmin

/-- Full-coverage mechanism form: if every `h` follows from `Q` at all
strictly smaller ranks, then `Q` holds everywhere. -/
theorem full_coverage_of_rank_step {rank : ℕ → ℕ} {Q : ℕ → Prop}
    (hstep : ∀ h : ℕ, (∀ c : ℕ, rank c < rank h → Q c) → Q h) :
    ∀ h : ℕ, Q h := by
  have key : ∀ n : ℕ, ∀ h : ℕ, rank h = n → Q h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h hh
      exact hstep h (fun c hc => ih (rank c) (by omega) c rfl)
  exact fun h => key (rank h) h rfl

end MechanismStrength
