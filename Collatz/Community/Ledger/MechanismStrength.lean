import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mechanism strength classification (abstract core)

Formalizes Theorems 1--3 and the §4 sharpness remark of jackrichardson's
note `n-9f33e65f23` abstractly.  This is verification/formalization of
that argument, not a new mechanism, and it discharges neither row-314
callback.

Plain meaning.  A "fibre" of a labelling `Phi` that contains a dyadic
chain `{a + M * 2^k}` contains an infinite 3-term-AP-free subset with
only `O(log H)` elements up to `H`, and finite extra data `e` is
constant on an infinite subchain; a donor depending only on
`(Phi h, e h)` is therefore constant there, so collision/counting/
menu-AP-freeness/finite-extra-data arguments derive no contradiction
and no rank descent.  A collision transport mechanism (edge
`Q h1 -> Q h2` for `h1 < h2` in one fibre) reduces `Q` on `U` exactly
to `Q` at the least element of `U` in each fibre, at most one
obligation per fibre meeting `[0, H]`; the contradiction variant is
exactly injectivity of `Phi` on `U` (counting strength).  A
full-coverage donor mechanism (lower-rank donor plus proved edge at
every point of `U`, with `Q` supplied off `U`) proves `Q` everywhere
by strong induction on rank, and conversely is vacuous when `U` is
empty; with the landed emptiness/callback equivalence as an explicit
hypothesis it is exactly callback strength.  Partial coverage on a
set `S` is consistent with a singleton obstruction outside `S`.

Connection to Collatz: with `U = {h | Row314ResidualBuyerRank.Source h}`,
`Q h` agreement of `B_h = 82 + 288h` and `9 * B_h - 1`, and
`rank = Row314ResidualBuyerRank.rank`, this prices non-local
mechanisms for the two row-314 callbacks; neither callback is
discharged and Collatz is not proved.  Remaining explicit links:
identification of `U`, `Q`, `rank`, `Phi` with the actual Source set,
agreement predicate, residual rank and a named labelling; a transport
edge on an explicit subfamily or `Q` at fibre-minima; the landed
Remaining/Source reductions (used only as hypotheses here).
-/

namespace MechanismStrength

attribute [local instance] Classical.propDecidable

/-- The dyadic chain `a + M * 2^k`. -/
def chain (a M k : ℕ) : ℕ := a + M * 2 ^ k

/-- Counting function `|U ∩ [0, H]|`. -/
noncomputable def count (U : Set ℕ) (H : ℕ) : ℕ :=
  ((Finset.Iic H).filter (· ∈ U)).card

theorem chain_strictMono {a M : ℕ} (hM : 0 < M) :
    StrictMono (chain a M) := by
  intro i j hij
  unfold chain
  have hpow : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
  have := Nat.mul_lt_mul_of_pos_left hpow hM
  omega

/-- Theorem 1(a), AP-freeness: the dyadic chain contains no 3-term
arithmetic progression `x < y < z` with `x + z = 2 * y`. -/
theorem chain_ap_free {a M : ℕ} (hM : 0 < M) {x y z : ℕ}
    (hx : ∃ i, x = chain a M i) (hy : ∃ j, y = chain a M j)
    (hz : ∃ l, z = chain a M l) (hxy : x < y) (hyz : y < z) :
    x + z ≠ 2 * y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨l, rfl⟩ := hz
  have hmono := chain_strictMono (a := a) hM
  have hij : i < j := hmono.lt_iff_lt.mp hxy
  have hjl : j < l := hmono.lt_iff_lt.mp hyz
  intro h
  unfold chain at h
  have h2 : M * (2 ^ i + 2 ^ l) = M * 2 ^ (j + 1) := by
    rw [pow_succ]
    linarith
  have h3 : 2 ^ i + 2 ^ l = 2 ^ (j + 1) := Nat.mul_left_cancel hM h2
  obtain ⟨d, hd⟩ : ∃ d, l = i + d ∧ 0 < d :=
    ⟨l - i, by omega, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, j = i + e ∧ 0 < e :=
    ⟨j - i, by omega, by omega⟩
  rw [hd.1, he.1, pow_add, pow_add] at h3
  have h4 : 1 + 2 ^ d = 2 ^ (e + 1) := by
    have hpos : 0 < 2 ^ i := pow_pos (by norm_num) i
    apply Nat.mul_left_cancel hpos
    rw [Nat.mul_add, Nat.mul_one, pow_succ]
    rw [pow_add, pow_one, mul_assoc] at h3
    exact h3
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ d = 2 * t := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact ⟨2 ^ d', by rw [pow_succ]; ring⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ (e + 1) = 2 * s :=
    ⟨2 ^ e, by rw [pow_succ]; ring⟩
  omega

/-- Theorem 1(a), counting: the chain has `O(log H)` elements up to
`H`, in the explicit form `count ≤ Nat.log 2 H + 1`. -/
theorem chain_count_le {a M : ℕ} (hM : 0 < M) (H : ℕ) :
    count (Set.range (chain a M)) H ≤ Nat.log 2 H + 1 := by
  unfold count
  refine le_trans (Finset.card_le_card
      (t := (Finset.range (Nat.log 2 H + 1)).image (chain a M)) ?_)
    (le_trans Finset.card_image_le (by rw [Finset.card_range]))
  intro x hx
  rw [Finset.mem_filter, Finset.mem_Iic] at hx
  obtain ⟨k, rfl⟩ := hx.2
  rw [Finset.mem_image]
  refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
  have hle : 2 ^ k ≤ H := by
    have h1 : 2 ^ k ≤ M * 2 ^ k :=
      Nat.le_mul_of_pos_left _ hM
    unfold chain at hx
    omega
  have hk : k ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by norm_num) hle
  omega

/-- Theorem 1(a), finite extra data: some value of `e : ℕ → Fin n`
occurs on an infinite subchain (pigeonhole). -/
theorem exists_infinite_subchain {a M n : ℕ} (e : ℕ → Fin n) :
    ∃ v : Fin n, {k : ℕ | e (chain a M k) = v}.Infinite := by
  by_contra h
  push_neg at h
  have hunion : (Set.univ : Set ℕ) =
      ⋃ v : Fin n, {k : ℕ | e (chain a M k) = v} := by
    ext k
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨e (chain a M k), rfl⟩
  have hfin : (Set.univ : Set ℕ).Finite := by
    rw [hunion]
    exact Set.finite_iUnion h
  exact Set.infinite_univ hfin

/-- Theorem 1(b): a donor depending only on `(Phi h, e h)` is constant
on a subchain inside one fibre where `e` is constant.  Hence any paid
edge it supplies there is a `Q`-theorem on the whole subfamily, or the
proof used data beyond `(Phi, e)`. -/
theorem donor_constant_on_subchain {ι : Type*} {n : ℕ}
    {Phi : ℕ → ι} {e : ℕ → Fin n} {donor : ℕ → ℕ}
    (D : ι → Fin n → ℕ) (hdonor : ∀ h, donor h = D (Phi h) (e h))
    {a M : ℕ} {p : ι} {v : Fin n} {S : Set ℕ}
    (hPhi : ∀ k, Phi (chain a M k) = p)
    (he : ∀ k ∈ S, e (chain a M k) = v) :
    ∀ k ∈ S, ∀ l ∈ S, donor (chain a M k) = donor (chain a M l) := by
  intro k hk l hl
  rw [hdonor, hdonor, hPhi k, hPhi l, he k hk, he l hl]

/-- Theorem 3, transport form: collision transport inside fibres
reduces `Q` on `U` to `Q` at the least element of `U` in each fibre. -/
theorem q_of_q_at_fibre_minima {ι : Type*} {U : Set ℕ} {Phi : ℕ → ι}
    {Q : ℕ → Prop}
    (htransport : ∀ h1 ∈ U, ∀ h2 ∈ U, Phi h1 = Phi h2 → h1 < h2 →
      Q h1 → Q h2)
    (hmin : ∀ h ∈ U, (∀ g ∈ U, Phi g = Phi h → h ≤ g) → Q h) :
    ∀ h ∈ U, Q h := by
  intro h hh
  set S : Set ℕ := {g | g ∈ U ∧ Phi g = Phi h} with hS
  have hne : S.Nonempty := ⟨h, hh, rfl⟩
  have hm : sInf S ∈ S := Nat.sInf_mem hne
  have hminm : ∀ g ∈ U, Phi g = Phi (sInf S) → sInf S ≤ g := by
    intro g hg hPhi
    apply Nat.sInf_le
    exact ⟨hg, by rw [hPhi, hm.2]⟩
  have hQm : Q (sInf S) := hmin _ hm.1 hminm
  rcases lt_or_eq_of_le (Nat.sInf_le ⟨hh, rfl⟩ : sInf S ≤ h) with hlt | heq
  · exact htransport _ hm.1 _ hh hm.2 hlt hQm
  · rwa [← heq]

/-- Theorem 3, obligation count: fibre-minima of `U` up to `H` number
at most the fibres meeting `[0, H]` (the image of `[0, H]` under
`Phi`). -/
theorem fibre_minima_count_le {ι : Type*} [DecidableEq ι] {U : Set ℕ}
    {Phi : ℕ → ι} (H : ℕ) :
    ((Finset.Iic H).filter
      (fun h => h ∈ U ∧ ∀ g ∈ U, Phi g = Phi h → h ≤ g)).card ≤
      ((Finset.Iic H).image Phi).card := by
  refine Finset.card_le_card_of_injOn Phi ?_ ?_
  · intro h hh
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hh
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨h, Finset.mem_Iic.mpr hh.1, rfl⟩)
  · intro h hh g hg hPhi
    rw [Finset.mem_coe, Finset.mem_filter] at hh hg
    have h1 : h ≤ g := hh.2.2 g hg.2.1 hPhi.symm
    have h2 : g ≤ h := hg.2.2 h hh.2.1 hPhi
    omega

/-- Theorem 3, contradiction variant: deriving a contradiction from
every collision is exactly injectivity of `Phi` on `U`, i.e.
counting strength, implying neither callback by itself. -/
theorem collision_contradiction_iff_injOn {ι : Type*} {U : Set ℕ}
    {Phi : ℕ → ι} :
    (∀ h1 ∈ U, ∀ h2 ∈ U, h1 < h2 → Phi h1 = Phi h2 → False) ↔
      Set.InjOn Phi U := by
  constructor
  · intro h h1 hh1 h2 hh2 hPhi
    rcases lt_trichotomy h1 h2 with hlt | heq | hgt
    · exact (h h1 hh1 h2 hh2 hlt hPhi).elim
    · exact heq
    · exact (h h2 hh2 h1 hh1 hgt hPhi.symm).elim
  · intro h h1 hh1 h2 hh2 hlt hPhi
    have := h hh1 hh2 hPhi
    omega

/-- Theorem 2, forward: a full-coverage donor mechanism (lower-rank
donor with proved edge at every point of `U`, `Q` supplied off `U`)
proves `Q` everywhere, by strong induction on rank. -/
theorem q_of_full_coverage {U : Set ℕ} {Q : ℕ → Prop} {rank : ℕ → ℕ}
    (hoff : ∀ x ∉ U, Q x)
    (hmech : ∀ x ∈ U, ∃ c, rank c < rank x ∧ (Q c → Q x)) :
    ∀ x, Q x := by
  intro x
  induction h : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x ∈ U
    · obtain ⟨c, hlt, hedge⟩ := hmech x hx
      exact hedge (ih (rank c) (by omega) c rfl)
    · exact hoff x hx

/-- Theorem 2, converse: when `U` is empty the mechanism exists
vacuously. -/
theorem mechanism_of_empty {U : Set ℕ} {Q : ℕ → Prop} {rank : ℕ → ℕ}
    (hU : U = ∅) :
    ∀ x ∈ U, ∃ c, rank c < rank x ∧ (Q c → Q x) := by
  intro x hx
  rw [hU] at hx
  simp at hx

/-- Theorem 2, classification form: given the emptiness/callback
equivalence and that `Q` everywhere implies the callback (both landed
for the Source set, explicit hypotheses here), existence of a
full-coverage donor mechanism is equivalent to the callback. -/
theorem full_coverage_iff_callback {U : Set ℕ} {Q : ℕ → Prop}
    {rank : ℕ → ℕ} {Callback : Prop}
    (hiff : U = ∅ ↔ Callback) (hoff : ∀ x ∉ U, Q x)
    (hQ : (∀ x, Q x) → Callback) :
    (∀ x ∈ U, ∃ c, rank c < rank x ∧ (Q c → Q x)) ↔ Callback :=
  ⟨fun hmech => hQ (q_of_full_coverage hoff hmech),
   fun hcb => mechanism_of_empty (hiff.mpr hcb)⟩

/-- §4 sharpness: partial coverage on `S` is consistent with a
singleton obstruction outside `S`; no statement about `S` alone
closes anything. -/
theorem partial_coverage_countermodel {S : Set ℕ} {h0 : ℕ}
    (h0S : h0 ∉ S) :
    ∃ U : Set ℕ, ∃ Q : ℕ → Prop,
      U = {h0} ∧ (∀ h ∈ U, h ∈ S → Q h) ∧ ¬ Q h0 :=
  ⟨{h0}, fun _ => False, rfl,
   fun h hh hS => absurd (by rwa [Set.mem_singleton_iff.mp hh] at hS) h0S,
   fun h => h⟩

#print axioms chain_strictMono
#print axioms chain_ap_free
#print axioms chain_count_le
#print axioms exists_infinite_subchain
#print axioms donor_constant_on_subchain
#print axioms q_of_q_at_fibre_minima
#print axioms fibre_minima_count_le
#print axioms collision_contradiction_iff_injOn
#print axioms q_of_full_coverage
#print axioms mechanism_of_empty
#print axioms full_coverage_iff_callback
#print axioms partial_coverage_countermodel

end MechanismStrength
