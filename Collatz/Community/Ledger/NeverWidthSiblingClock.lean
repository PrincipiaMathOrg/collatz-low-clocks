import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
NEVER width criterion and sibling clock lower bound, abstract core
(part `lean-9d132a78c638`, jackrichardson `n-4aeb483a2a`).

Plain statement.  (1) For a binary forest whose true width `R d`
satisfies the branching identity `R (d+1) = R d + c d` (`c d` = open
cylinders meeting the never set in both children), width is
nondecreasing, its increment is exactly `c d`, and bounded width is
equivalent to branching eventually stopping.  With the explicit
separation/compactness inputs (finite never set: width eventually
its size; infinite never set: width unbounded), finiteness is
equivalent to bounded width.  (2) Integer-label sibling model: if
two shortcut orbits start at distance divisible by `2^(d-1)`, their
parities agree at every step `j` with `j + V < d - 1` (in fact at
every `j < d - 1`); hence a walk certificate whose hops all transfer
to the separated centre when their steps satisfy that bound must
contain a hop of step at least `d - V`.  No bounded-clock menu
closes all deep siblings.

Explicit inputs, not proved here: identification of `R, c` with an
actual pool forest and its never set, separation/compactness there,
the rational-centre label model (slope-odd labels, `v2(t-t0)=d-1`,
`V` the maximum orbit valuation, psi separation) and the hop
transfer to the centre, pool width behaviour, and composition
toward `Remaining`, `noDivergentOrbit`, or `noNontrivialCycle`.
This is verification/formalization of jackrichardson's argument, not
a new mechanism.  Neither callback is discharged.
-/

namespace NeverWidthSiblingClock

/-- Width is nondecreasing from the branching identity. -/
theorem width_monotone {R c : ℕ → ℕ}
    (hbranch : ∀ d, R (d + 1) = R d + c d) : Monotone R := by
  apply monotone_nat_of_le_succ
  intro d
  rw [hbranch d]
  omega

/-- The width increment is exactly the both-children count. -/
theorem width_increment {R c : ℕ → ℕ}
    (hbranch : ∀ d, R (d + 1) = R d + c d) (d : ℕ) :
    R (d + 1) - R d = c d := by
  rw [hbranch d]
  omega

/-- If branching eventually stops, width is eventually constant. -/
theorem width_eventually_constant_of_branching_stops {R c : ℕ → ℕ}
    (hbranch : ∀ d, R (d + 1) = R d + c d)
    (hstop : ∃ D, ∀ d ≥ D, c d = 0) :
    ∃ D, ∀ d ≥ D, R d = R D := by
  obtain ⟨D, hD⟩ := hstop
  refine ⟨D, fun d hd => ?_⟩
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [hbranch n, hD n hn, ih]
      omega

/-- Bounded width iff branching eventually stops.  The reverse
direction uses that a bounded monotone natural sequence attains its
supremum: some `R D` is maximal, after which every increment is 0. -/
theorem bounded_iff_branching_stops {R c : ℕ → ℕ}
    (hbranch : ∀ d, R (d + 1) = R d + c d) :
    (∃ B, ∀ d, R d ≤ B) ↔ ∃ D, ∀ d ≥ D, c d = 0 := by
  constructor
  · rintro ⟨B, hB⟩
    -- The set of values is a nonempty bounded subset of ℕ, so it has
    -- a maximum, attained at some depth D.
    have hne : (Set.range R).Nonempty := ⟨R 0, 0, rfl⟩
    have hbdd : BddAbove (Set.range R) := ⟨B, by rintro _ ⟨d, rfl⟩; exact hB d⟩
    obtain ⟨D, hD⟩ := Nat.sSup_mem hne hbdd
    refine ⟨D, fun d hd => ?_⟩
    have hmax : ∀ e, R e ≤ R D := by
      intro e
      have : R e ≤ sSup (Set.range R) :=
        le_csSup hbdd ⟨e, rfl⟩
      rwa [← hD] at this
    have hmono := width_monotone hbranch
    have h1 : R d = R D := le_antisymm (hmax d) (hmono hd)
    have h2 : R (d + 1) = R D := le_antisymm (hmax (d + 1)) (hmono (by omega))
    have := hbranch d
    omega
  · intro hstop
    obtain ⟨D, hD⟩ := width_eventually_constant_of_branching_stops hbranch hstop
    refine ⟨R D, fun d => ?_⟩
    by_cases hd : d ≥ D
    · rw [hD d hd]
    · exact width_monotone hbranch (by omega : d ≤ D)

/-- Finite iff bounded, as an assembly from the explicit
separation/compactness inputs: finiteness (with size `m`) gives
width eventually `m`; infiniteness gives unbounded width.  The
proposition `Finite` is abstract here; its identification with an
actual never set is an explicit remaining link. -/
theorem finite_iff_bounded {R : ℕ → ℕ} {Finite : Prop} {m : ℕ}
    (hfin : Finite → ∃ D, ∀ d ≥ D, R d = m)
    (hinf : ¬ Finite → ∀ B, ∃ d, B < R d) :
    Finite ↔ ∃ B, ∀ d, R d ≤ B := by
  constructor
  · intro hF
    obtain ⟨D, hD⟩ := hfin hF
    -- Bound by the maximum on the finite initial segment and `m`.
    refine ⟨((Finset.range (D + 1)).sup R : ℕ) + m, fun d => ?_⟩
    by_cases hd : d ≥ D
    · rw [hD d hd]
      omega
    · have hmem : d ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
      have := Finset.le_sup (s := Finset.range (D + 1)) (f := R) hmem
      omega
  · rintro ⟨B, hB⟩
    by_contra hF
    obtain ⟨d, hd⟩ := hinf hF B
    exact absurd (hB d) (by omega)

/-- Infinite case: width tends to infinity (elementary form), from
monotonicity and unboundedness. -/
theorem width_tendsto_of_unbounded {R c : ℕ → ℕ}
    (hbranch : ∀ d, R (d + 1) = R d + c d)
    (hunb : ∀ B, ∃ d, B < R d) :
    ∀ B, ∃ D, ∀ d ≥ D, B < R d := by
  intro B
  obtain ⟨D, hD⟩ := hunb B
  exact ⟨D, fun d hd => lt_of_lt_of_le hD (width_monotone hbranch hd)⟩

/-- Shortcut map on integers. -/
def T (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

theorem T_of_even {x : ℤ} (hx : Even x) : T x = x / 2 := by
  unfold T
  rw [ite_eq_left hx]

theorem T_of_odd {x : ℤ} (hx : ¬ Even x) : T x = (3 * x + 1) / 2 := by
  unfold T
  rw [ite_eq_right hx]

/-- Parity agreement from an even difference. -/
theorem even_iff_of_even_sub {x y : ℤ} (h : Even (x - y)) :
    Even x ↔ Even y := by
  obtain ⟨k, hk⟩ := h
  constructor <;> intro hxy
  · obtain ⟨m, hm⟩ := hxy
    exact ⟨m - k, by omega⟩
  · obtain ⟨m, hm⟩ := hxy
    exact ⟨m + k, by omega⟩

/-- One step: if the difference is divisible by `2^(e+1)` then the
parities agree and the next difference is divisible by `2^e`. -/
theorem step_diff_dvd {x y : ℤ} {e : ℕ}
    (h : (2 : ℤ) ^ (e + 1) ∣ x - y) :
    (Even x ↔ Even y) ∧ (2 : ℤ) ^ e ∣ T x - T y := by
  have heven : Even (x - y) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨2 ^ e * k, ?_⟩
    rw [hk]
    ring
  have hpar : Even x ↔ Even y := even_iff_of_even_sub heven
  refine ⟨hpar, ?_⟩
  obtain ⟨k, hk⟩ := h
  by_cases hx : Even x
  · have hy : Even y := hpar.mp hx
    rw [T_of_even hx, T_of_even hy]
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨k, ?_⟩
    have hxy : x - y = 2 * (a - b) := by omega
    have hdiv : (x / 2) - (y / 2) = a - b := by omega
    rw [hdiv]
    have : a - b = 2 ^ e * k := by
      have hk2 : x - y = 2 * (2 ^ e * k) := by rw [hk]; ring
      omega
    rw [this]
  · have hy : ¬ Even y := fun hy => hx (hpar.mpr hy)
    rw [T_of_odd hx, T_of_odd hy]
    obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hx
    obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hy
    refine ⟨3 * k, ?_⟩
    have hhalf : (x - y) / 2 = 2 ^ e * k := by
      have hk2 : x - y = 2 * (2 ^ e * k) := by rw [hk]; ring
      omega
    have hdiv : (3 * x + 1) / 2 - (3 * y + 1) / 2 = 3 * ((x - y) / 2) := by
      omega
    rw [hdiv, hhalf]
    ring

/-- Word agreement, integer-label model: if the initial difference
is divisible by `2^(d-1)`, parities agree at every step `j` with
`j + V < d - 1` (the proof gives every `j < d - 1`; `V` is the
centre orbit valuation bound in the rational model, where it is
load-bearing). -/
theorem word_agreement {x y : ℤ} {d V j : ℕ}
    (h0 : (2 : ℤ) ^ (d - 1) ∣ x - y)
    (hj : j + V < d - 1) :
    Even (T^[j] x) ↔ Even (T^[j] y) := by
  -- Strengthened induction: difference divisible by 2^(d-1-j).
  have hd2 : 2 ≤ d := by omega
  have key : ∀ j, j < d - 1 →
      (2 : ℤ) ^ (d - 1 - j) ∣ T^[j] x - T^[j] y ∧
      (Even (T^[j] x) ↔ Even (T^[j] y)) := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
        refine ⟨h0, ?_⟩
        have h1 : (2 : ℤ) ∣ x - y := by
          obtain ⟨k, hk⟩ := h0
          refine ⟨2 ^ (d - 2) * k, ?_⟩
          rw [hk]
          have hdeq : d - 1 = (d - 2) + 1 := by omega
          rw [hdeq, pow_succ]
          ring
        exact even_iff_of_even_sub (by obtain ⟨k, hk⟩ := h1; exact ⟨k, by omega⟩)
    | succ j ih =>
        intro hj1
        have hj0 : j < d - 1 := by omega
        obtain ⟨hdvd, -⟩ := ih hj0
        have hstep : (2 : ℤ) ^ ((d - 1 - (j + 1)) + 1) ∣ T^[j] x - T^[j] y := by
          have heq : d - 1 - (j + 1) + 1 = d - 1 - j := by omega
          rwa [heq]
        obtain ⟨hpar, hdvd'⟩ := step_diff_dvd hstep
        refine ⟨?_, ?_⟩
        · have e1 : T^[j + 1] x = T (T^[j] x) := Function.iterate_succ_apply' T j x
          have e2 : T^[j + 1] y = T (T^[j] y) := Function.iterate_succ_apply' T j y
          rw [e1, e2]
          exact hdvd'
        · have e1 : T^[j + 1] x = T (T^[j] x) := Function.iterate_succ_apply' T j x
          have e2 : T^[j + 1] y = T (T^[j] y) := Function.iterate_succ_apply' T j y
          rw [e1, e2]
          -- Parity at step j+1 from the remaining divisibility:
          -- exponent d-1-(j+1) ≥ 1 since j+1 < d-1.
          have h2dvd : (2 : ℤ) ∣ T (T^[j] x) - T (T^[j] y) := by
            obtain ⟨k, hk⟩ := hdvd'
            refine ⟨2 ^ (d - 1 - (j + 1) - 1) * k, ?_⟩
            rw [hk]
            have hdeq : d - 1 - (j + 1) = (d - 1 - (j + 1) - 1) + 1 := by omega
            rw [hdeq, pow_succ]
            have hexp : d - 1 - (j + 1) - 1 + 1 - 1 = d - 1 - (j + 1) - 1 := by omega
            rw [hexp]
            ring
          exact even_iff_of_even_sub
            (by obtain ⟨k, hk⟩ := h2dvd; exact ⟨k, by omega⟩)
  exact (key j (by omega)).2

/-- Hop clock lower bound: if every hop step `M` with `M + V < d - 1`
would transfer to the centre and contradict separation (the
explicit transfer/separation input), then some hop has
`d ≤ V + M`, i.e. `M ≥ d - V`. -/
theorem exists_hop_ge {hops : List ℕ} {d V : ℕ}
    (htransfer : (∀ M ∈ hops, M + V < d - 1) → False) :
    ∃ M ∈ hops, d ≤ V + M + 1 := by
  by_contra hcon
  push Not at hcon
  apply htransfer
  intro M hM
  have := hcon M hM
  omega

/-- Bounded-clock menu corollary: a certificate with all hop steps
at most `M0` cannot close a sibling with `d > V + M0 + 1`, under
the same transfer/separation input. -/
theorem no_bounded_menu {hops : List ℕ} {d V M0 : ℕ}
    (hbound : ∀ M ∈ hops, M ≤ M0)
    (htransfer : (∀ M ∈ hops, M + V < d - 1) → False)
    (hd : V + M0 + 1 < d) : False := by
  obtain ⟨M, hM, hge⟩ := exists_hop_ge htransfer
  have := hbound M hM
  omega

/-- Explicit centre orbit from the note: `rho1(t0) = -15` reaches
`-1` in seven steps, with maximum 2-adic valuation 4 at `-16`
(divisible by 16, not by 32). -/
theorem centre_orbit :
    T^[7] (-15) = -1 ∧ (16 : ℤ) ∣ T^[3] (-15) ∧ ¬ (32 : ℤ) ∣ T^[3] (-15) := by
  decide

end NeverWidthSiblingClock

#print axioms NeverWidthSiblingClock.width_monotone
#print axioms NeverWidthSiblingClock.width_increment
#print axioms NeverWidthSiblingClock.width_eventually_constant_of_branching_stops
#print axioms NeverWidthSiblingClock.bounded_iff_branching_stops
#print axioms NeverWidthSiblingClock.finite_iff_bounded
#print axioms NeverWidthSiblingClock.width_tendsto_of_unbounded
#print axioms NeverWidthSiblingClock.step_diff_dvd
#print axioms NeverWidthSiblingClock.word_agreement
#print axioms NeverWidthSiblingClock.exists_hop_ge
#print axioms NeverWidthSiblingClock.no_bounded_menu
#print axioms NeverWidthSiblingClock.centre_orbit
