import Mathlib.Tactic

/-!
# Receiver o29–31 Paid splice, conditional assembly

Guard certificates for all 26,220,251 receiver templates at
`o = 29, 30, 31` are verified in findings note `n-2d47fd1b2e`
(max shadow clock `i* = 262`, max guard `G = 210`, zero failures),
and `oorWitness` at least guard representatives in `n-d4e9512b6f`
(zero failures). Exact depth-31 union: kept `26,167,728` classes,
gain `39752612 / 3^31`, `U31 = 149988428 / 3^31`.

This file formalizes the conditional assembly only: the imported
interfaces (bridge, `Small`, oor transport, phase, A-receiver
rejoin) are explicit hypotheses, packaged as `SpliceInterfaces`.
Nothing here asserts those interfaces, `oorWitness` for general
`k`, or any pointwise cover.
-/

namespace CollatzConjecture.ReceiverO2931PaidSplice

/-- Exact template counts by shell, from the validated DP/audit. -/
theorem template_counts :
    701878 + 3995567 + 21522806 = 26220251 ∧
    700939 + 3988686 + 21478103 = 26167728 ∧
    26220251 - 26167728 = 52523 := by
  decide

/-- Guard-77 versus rescued split over all o29–31 templates. -/
theorem guard_split :
    25675958 + 544293 = 26220251 := by
  decide

/-- Exact union gain numerator at depth 31:
`700939 * 9 + 3988686 * 3 + 21478103 = 39752612`, and
`U31` numerator `149988428` over `3^31`. -/
theorem union_numerators :
    700939 * 9 + 3988686 * 3 + 21478103 = 39752612 ∧
    39752612 < 149988428 := by
  decide

/-- Imported interfaces for one receiver template, as hypotheses.
`Paid`, `Small`, `Oor` are abstract predicates on the parameter
`k`; `bridge` is the template bridge conclusion, `small` the
guard-coupled `Small(c)` certificate conclusion, `oor` the
`oorWitness (B k)` hypothesis, and `assemble` the imported
splice assembly (below/interval/phase/A-receiver rejoin/oor
transport) turning those three inputs into `Paid`. -/
structure SpliceInterfaces (Paid Small Oor Bridge : ℕ → Prop) : Prop where
  assemble : ∀ k : ℕ, Bridge k → Small k → Oor k → Paid k

/-- Conditional Paid splice on a guard progression: if the bridge
and `Small` conclusions hold at every `k` in the progression
(guard certificate, verified computationally for o29–31) and
`oorWitness` holds at those `k`, then `Paid` holds there. -/
theorem paid_on_progression {Paid Small Oor Bridge : ℕ → Prop}
    (I : SpliceInterfaces Paid Small Oor Bridge)
    {k0 modulus : ℕ}
    (bridge : ∀ s : ℕ, Bridge (k0 + modulus * s))
    (small : ∀ s : ℕ, Small (k0 + modulus * s))
    (oor : ∀ s : ℕ, Oor (k0 + modulus * s)) :
    ∀ s : ℕ, Paid (k0 + modulus * s) :=
  fun s => I.assemble _ (bridge s) (small s) (oor s)

/-- Finite-family version: Paid on each of finitely many guard
progressions, given the interfaces and per-progression inputs. -/
theorem paid_on_family {Paid Small Oor Bridge : ℕ → Prop}
    (I : SpliceInterfaces Paid Small Oor Bridge)
    {ι : Type} (prog : ι → ℕ × ℕ)
    (bridge : ∀ (i : ι) (s : ℕ), Bridge ((prog i).1 + (prog i).2 * s))
    (small : ∀ (i : ι) (s : ℕ), Small ((prog i).1 + (prog i).2 * s))
    (oor : ∀ (i : ι) (s : ℕ), Oor ((prog i).1 + (prog i).2 * s)) :
    ∀ (i : ι) (s : ℕ), Paid ((prog i).1 + (prog i).2 * s) :=
  fun i s => I.assemble _ (bridge i s) (small i s) (oor i s)

end CollatzConjecture.ReceiverO2931PaidSplice
