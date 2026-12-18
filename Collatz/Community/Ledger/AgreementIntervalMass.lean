import Mathlib
import Collatz.Community.Ledger.AgreementRun
import Collatz.Community.Ledger.FixedWordHellinger

/-!
# Agreement-interval pair mass (generic-slope fiber instantiation)

lean-g, 2026-12-16.

Generic-slope assembly (`n-6d21bfbde3` sec. 2): the few-mismatch mass
is bounded on paper by a union bound over agreement-interval starting
positions, each prescribed agreement bit costing a factor at most `p`.
The landed `UnionBound.sum_sqrt_mu_le_of_fiber` takes that fiber bound
as a hypothesis.  This file instantiates the fiber: for a fixed word
`w = pre ++ (mid ++ post)`, the total pair-process mass of second words
agreeing with `w` on the whole middle segment `mid` is at most
`p ^ mid.length * (3 / 2) ^ (pre.length + post.length)`, for
`1 / 2 <= p <= 1`.  The middle segment contributes its Bernoulli weight
`mu p mid <= p ^ mid.length` (landed `pairProb_le_pow` mechanism, here
`mu_le_pow`), and the two free segments contribute at most
`(3 / 2) ^ length` each (landed `sum_pairProb_allWords_le`).

Scope: abstract coupled Bool words.  Identifying a concrete coupled
family's few-mismatch words with such interval slices (starting
position key, endpoint congruence prescribing the bits, valuation
bound) remains paper-only; no generic-slope estimate, S cover, or
callback is proved here.
-/

namespace TiltWeight

/-- Pair-process probability factors over a common append split. -/
theorem pairProb_append (p : ℝ) :
    ∀ (a a' b b' : List Bool), a.length = a'.length →
      pairProb p (a ++ b) (a' ++ b') =
        pairProb p a a' * pairProb p b b' := by
  intro a
  induction a with
  | nil =>
      intro a' b b' hlen
      cases a' with
      | nil => simp [pairProb_nil_left]
      | cons x a' => simp at hlen
  | cons x a ih =>
      intro a' b b' hlen
      cases a' with
      | nil => simp at hlen
      | cons y a' =>
          have hlen' : a.length = a'.length := by simpa using hlen
          show pairProb p (x :: (a ++ b)) (y :: (a' ++ b')) = _
          rw [pairProb_cons_cons, ih a' b b' hlen',
            pairProb_cons_cons]
          ring

/-- On the diagonal the pair-process probability is the Bernoulli
weight. -/
theorem pairProb_self (p : ℝ) (w : List Bool) :
    pairProb p w w = mu p w := by
  induction w with
  | nil => simp [pairProb_nil_left, mu_nil]
  | cons a w ih =>
      rw [pairProb_cons_cons, mu_cons, ih]
      simp

/-- Every prescribed bit costs at most `p` when `1 / 2 <= p <= 1`:
the Bernoulli weight of a word is at most `p ^ length`. -/
theorem mu_le_pow {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    (w : List Bool) :
    mu p w ≤ p ^ w.length := by
  induction w with
  | nil => simp [mu_nil]
  | cons a w ih =>
      rw [mu_cons, List.length_cons, pow_succ']
      have hfac : (if a then p else 1 - p) ≤ p := by
        cases a <;> simp <;> linarith
      have hfac0 : 0 ≤ (if a then p else 1 - p) := by
        cases a <;> simp <;> linarith
      exact mul_le_mul hfac ih (mu_nonneg (by linarith) hp1 w)
        (by linarith)

/-- Product form of the agreement-interval slice mass: summing over
free prefix/suffix words with the middle segment fixed to `mid`, the
pair mass against `pre ++ (mid ++ post)` is at most
`p ^ mid.length * (3 / 2) ^ (pre.length + post.length)`. -/
theorem sum_pairProb_agree_mid_le {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (pre mid post : List Bool) :
    (∑ q ∈ (allWords pre.length) ×ˢ (allWords post.length),
        pairProb p (pre ++ (mid ++ post)) (q.1 ++ (mid ++ q.2))) ≤
      p ^ mid.length * (3 / 2 : ℝ) ^ (pre.length + post.length) := by
  have hfactor : ∀ q ∈ (allWords pre.length) ×ˢ (allWords post.length),
      pairProb p (pre ++ (mid ++ post)) (q.1 ++ (mid ++ q.2)) =
        (pairProb p pre q.1 * pairProb p post q.2) * mu p mid := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have h1 : q.1.length = pre.length :=
      (mem_allWords.mp hq1)
    have h2 : q.2.length = post.length :=
      (mem_allWords.mp hq2)
    rw [pairProb_append p pre q.1 (mid ++ post) (mid ++ q.2) h1.symm,
      pairProb_append p mid mid post q.2 rfl, pairProb_self]
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
  have hprod :
      (∑ q ∈ (allWords pre.length) ×ˢ (allWords post.length),
          pairProb p pre q.1 * pairProb p post q.2) =
        (∑ u ∈ allWords pre.length, pairProb p pre u) *
          (∑ v ∈ allWords post.length, pairProb p post v) := by
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
  rw [hprod]
  have hpre := sum_pairProb_allWords_le hp hp1 pre
  have hpost := sum_pairProb_allWords_le hp hp1 post
  have hpre0 : 0 ≤ ∑ u ∈ allWords pre.length, pairProb p pre u :=
    Finset.sum_nonneg fun u _ =>
      pairProb_nonneg (by linarith) hp1 pre u
  have hpost0 : 0 ≤ ∑ v ∈ allWords post.length, pairProb p post v :=
    Finset.sum_nonneg fun v _ =>
      pairProb_nonneg (by linarith) hp1 post v
  have hmu := mu_le_pow hp hp1 mid
  have hmu0 : 0 ≤ mu p mid := mu_nonneg (by linarith) hp1 mid
  calc (∑ u ∈ allWords pre.length, pairProb p pre u) *
          (∑ v ∈ allWords post.length, pairProb p post v) * mu p mid
      ≤ (3 / 2 : ℝ) ^ pre.length * (3 / 2 : ℝ) ^ post.length *
          p ^ mid.length := by
        exact mul_le_mul
          (mul_le_mul hpre hpost hpost0 (by positivity))
          hmu hmu0 (by positivity)
    _ = p ^ mid.length *
          (3 / 2 : ℝ) ^ (pre.length + post.length) := by
        rw [pow_add]; ring

/-- Image form: the pair mass of the agreement-interval slice
(second words with free prefix/suffix of the matching lengths and
middle segment fixed to `mid`) is at most
`p ^ mid.length * (3 / 2) ^ (pre.length + post.length)`.  This is the
fiber bound at one agreement-interval starting position, in the form
consumed by `sum_sqrt_mu_le_of_fiber`. -/
theorem sum_pairProb_agree_interval_le {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (pre mid post : List Bool) :
    (∑ w' ∈ ((allWords pre.length) ×ˢ (allWords post.length)).image
        (fun q => q.1 ++ (mid ++ q.2)),
        pairProb p (pre ++ (mid ++ post)) w') ≤
      p ^ mid.length * (3 / 2 : ℝ) ^ (pre.length + post.length) := by
  have hinj : Set.InjOn (fun q : List Bool × List Bool =>
        q.1 ++ (mid ++ q.2))
      ↑((allWords pre.length) ×ˢ (allWords post.length)) := by
    intro q hq r hr hEq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      mem_allWords] at hq hr
    obtain ⟨hpre_eq, hrest⟩ :=
      List.append_inj hEq (by rw [hq.1, hr.1])
    obtain ⟨-, hpost_eq⟩ := List.append_inj hrest rfl
    exact Prod.ext hpre_eq hpost_eq
  rw [Finset.sum_image hinj]
  exact sum_pairProb_agree_mid_le hp hp1 pre mid post

end TiltWeight
