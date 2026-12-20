import Mathlib

/-! Exact-rational mu = 3/13 barrier certificate from pool129
(delegate lean-3583a6ec8314; source thinking-b n-37a333287d,
script audit/verify_thinking_b_mu_barrier.py, pool
state/agents/thinking-b-10e7-ceg.json).

The float MILP optimum mu = 3/13 over the 129 pool constraints
is replaced by an exact certificate. Greedy minimization
(lean-h, 2026-12-16) shows only four pool constraints force
the bound: indices 54, 71, 111, 116, i.e. pool entries
(27340585, 9642019), (87, 0), (282071, 0), (285833, 0);
removing any one of the four lets mu reach the 0.26 cap in
the MILP, and the other 125 are redundant given these four.
Each constraint says some returning-word option
(score, S, landing V-level class) is good:
score + S * mu + Phi(land) - Phi(own) <= 0, with Phi(deep) = 0
and V-level classes indexed 0..8 for levels
0,-1,-2,-3,-4,-7,-8,-9,-10. The full option lists below are
the min-score option for each (S, landing class) pair among
uncapped score <= 25 returning words, exactly as generated
for the MILP. Hypotheses: mu >= 0, Phi >= -12 on landing
classes, and the deep bound Phi(i) + 23 * mu <= 13 on own
classes. Conclusion: mu <= 3/13, over the rationals, with no
floating point anywhere.

Proof: Pareto-prune dominated options (same landing class,
score and S both no smaller; mu >= 0), then discard options
that already force mu <= 3/13 via the deep bound or
Phi >= -12, leaving 2 * 2 * 6 * 6 dangerous branches, each
closed by exact linear arithmetic (Farkas). This complements
the mu = 3/13 potential formalization lean-856c1a133157
(landed externally): that exhibits Phi attaining Gamma
below 1.57672, this proves no V-level Phi >= -12 beats
mu = 3/13 on the pool. -/

namespace CollatzConjecture.MuBarrierCertificate


/-- Pareto-pruned form: the four essential pool constraints,
dominated options removed, imply `mu ≤ 3 / 13`. -/
theorem mu_le_of_pruned (phi : ℕ → ℚ) (mu : ℚ)
    (hmu : 0 ≤ mu)
    (hlo1 : -12 ≤ phi 1) (hlo5 : -12 ≤ phi 5) (hlo6 : -12 ≤ phi 6)
    (hlo7 : -12 ≤ phi 7) (hlo8 : -12 ≤ phi 8)
    (hdeep0 : phi 0 + 23 * mu ≤ 13) (hdeep1 : phi 1 + 23 * mu ≤ 13)
    (hdeep6 : phi 6 + 23 * mu ≤ 13) (hdeep7 : phi 7 + 23 * mu ≤ 13)
    (h54 :
      (21 : ℚ) + 9 * mu + 0 - phi 0 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 0 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 0 ≤ 0 ∨
      (4 : ℚ) + 16 * mu + 0 - phi 0 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 0 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 1 - phi 0 ≤ 0)
    (h71 :
      (2 : ℚ) + 8 * mu + 0 - phi 1 ≤ 0 ∨
      (21 : ℚ) + 9 * mu + phi 7 - phi 1 ≤ 0 ∨
      (-1 : ℚ) + 21 * mu + 0 - phi 1 ≤ 0)
    (h111 :
      (21 : ℚ) + 9 * mu + 0 - phi 6 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 6 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 6 ≤ 0 ∨
      (3 : ℚ) + 12 * mu + 0 - phi 6 ≤ 0 ∨
      (-3 : ℚ) + 13 * mu + 0 - phi 6 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 6 ≤ 0 ∨
      (-7 : ℚ) + 22 * mu + 0 - phi 6 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + phi 8 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 6 - phi 6 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 6 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 6 ≤ 0)
    (h116 :
      (2 : ℚ) + 8 * mu + 0 - phi 7 ≤ 0 ∨
      (-9 : ℚ) + 14 * mu + 0 - phi 7 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 7 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + phi 8 - phi 7 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 7 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 7 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 7 ≤ 0)
    : mu ≤ 3 / 13 := by
  have h54' : mu ≤ 3 / 13 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 0 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 1 - phi 0 ≤ 0 := by
    rcases h54 with h|h|h|h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (h))
    · exact Or.inr (Or.inr (h))
  have h71' : mu ≤ 3 / 13 ∨
      (2 : ℚ) + 8 * mu + 0 - phi 1 ≤ 0 ∨
      (-1 : ℚ) + 21 * mu + 0 - phi 1 ≤ 0 := by
    rcases h71 with h|h|h
    · exact Or.inr (Or.inl (h))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (h))
  have h111' : mu ≤ 3 / 13 ∨
      (3 : ℚ) + 12 * mu + 0 - phi 6 ≤ 0 ∨
      (-3 : ℚ) + 13 * mu + 0 - phi 6 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 6 ≤ 0 ∨
      (-7 : ℚ) + 22 * mu + 0 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 6 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 6 ≤ 0 := by
    rcases h111 with h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (h))
    · exact Or.inr (Or.inr (Or.inl (h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  have h116' : mu ≤ 3 / 13 ∨
      (2 : ℚ) + 8 * mu + 0 - phi 7 ≤ 0 ∨
      (-9 : ℚ) + 14 * mu + 0 - phi 7 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 7 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 7 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 7 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 7 ≤ 0 := by
    rcases h116 with h|h|h|h|h|h|h
    · exact Or.inr (Or.inl (h))
    · exact Or.inr (Or.inr (Or.inl (h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  rcases h54' with h | h54 | h54 <;>
    rcases h71' with h | h71 | h71 <;>
    rcases h111' with h | h111 | h111 | h111 | h111 | h111 | h111 <;>
    rcases h116' with h | h116 | h116 | h116 | h116 | h116 | h116 <;>
    linarith

/-- Full form: the four essential pool constraints with their
complete option lists (min score per `(S, landing class)` among
uncapped score `≤ 25` returning words) imply `mu ≤ 3 / 13`.
Together with the other 125 pool constraints being redundant
given these four, this is the exact-rational barrier
certificate for pool129: no V-level `Phi ≥ -12` with the deep
bound satisfies all pool constraints at any `mu > 3 / 13`. -/
theorem mu_le_of_pool129_essential (phi : ℕ → ℚ) (mu : ℚ)
    (hmu : 0 ≤ mu)
    (hlo1 : -12 ≤ phi 1) (hlo5 : -12 ≤ phi 5) (hlo6 : -12 ≤ phi 6)
    (hlo7 : -12 ≤ phi 7) (hlo8 : -12 ≤ phi 8)
    (hdeep0 : phi 0 + 23 * mu ≤ 13) (hdeep1 : phi 1 + 23 * mu ≤ 13)
    (hdeep6 : phi 6 + 23 * mu ≤ 13) (hdeep7 : phi 7 + 23 * mu ≤ 13)
    (h54 :
      (21 : ℚ) + 9 * mu + 0 - phi 0 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 0 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 0 ≤ 0 ∨
      (22 : ℚ) + 13 * mu + 0 - phi 0 ≤ 0 ∨
      (16 : ℚ) + 14 * mu + 0 - phi 0 ≤ 0 ∨
      (10 : ℚ) + 15 * mu + 0 - phi 0 ≤ 0 ∨
      (4 : ℚ) + 16 * mu + 0 - phi 0 ≤ 0 ∨
      (23 : ℚ) + 17 * mu + 0 - phi 0 ≤ 0 ∨
      (17 : ℚ) + 18 * mu + 0 - phi 0 ≤ 0 ∨
      (11 : ℚ) + 19 * mu + 0 - phi 0 ≤ 0 ∨
      (5 : ℚ) + 20 * mu + 0 - phi 0 ≤ 0 ∨
      (24 : ℚ) + 21 * mu + 0 - phi 0 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + 0 - phi 0 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + 0 - phi 0 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + 0 - phi 0 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 0 ≤ 0 ∨
      (25 : ℚ) + 25 * mu + 0 - phi 0 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 1 - phi 0 ≤ 0)
    (h71 :
      (2 : ℚ) + 8 * mu + 0 - phi 1 ≤ 0 ∨
      (21 : ℚ) + 9 * mu + phi 7 - phi 1 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 1 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 1 ≤ 0 ∨
      (3 : ℚ) + 12 * mu + 0 - phi 1 ≤ 0 ∨
      (22 : ℚ) + 13 * mu + 0 - phi 1 ≤ 0 ∨
      (16 : ℚ) + 14 * mu + 0 - phi 1 ≤ 0 ∨
      (10 : ℚ) + 15 * mu + 0 - phi 1 ≤ 0 ∨
      (4 : ℚ) + 16 * mu + 0 - phi 1 ≤ 0 ∨
      (23 : ℚ) + 17 * mu + 0 - phi 1 ≤ 0 ∨
      (17 : ℚ) + 18 * mu + 0 - phi 1 ≤ 0 ∨
      (11 : ℚ) + 19 * mu + 0 - phi 1 ≤ 0 ∨
      (5 : ℚ) + 20 * mu + 0 - phi 1 ≤ 0 ∨
      (-1 : ℚ) + 21 * mu + 0 - phi 1 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + 0 - phi 1 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + 0 - phi 1 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + 0 - phi 1 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + 0 - phi 1 ≤ 0)
    (h111 :
      (21 : ℚ) + 9 * mu + 0 - phi 6 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 6 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 6 ≤ 0 ∨
      (3 : ℚ) + 12 * mu + 0 - phi 6 ≤ 0 ∨
      (-3 : ℚ) + 13 * mu + 0 - phi 6 ≤ 0 ∨
      (16 : ℚ) + 14 * mu + 0 - phi 6 ≤ 0 ∨
      (10 : ℚ) + 15 * mu + 0 - phi 6 ≤ 0 ∨
      (4 : ℚ) + 16 * mu + 0 - phi 6 ≤ 0 ∨
      (-2 : ℚ) + 17 * mu + 0 - phi 6 ≤ 0 ∨
      (17 : ℚ) + 18 * mu + 0 - phi 6 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 6 ≤ 0 ∨
      (11 : ℚ) + 19 * mu + 0 - phi 6 ≤ 0 ∨
      (5 : ℚ) + 20 * mu + 0 - phi 6 ≤ 0 ∨
      (-1 : ℚ) + 21 * mu + 0 - phi 6 ≤ 0 ∨
      (-7 : ℚ) + 22 * mu + 0 - phi 6 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + phi 8 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + 0 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 6 - phi 6 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + 0 - phi 6 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 6 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + 0 - phi 6 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 6 ≤ 0)
    (h116 :
      (2 : ℚ) + 8 * mu + 0 - phi 7 ≤ 0 ∨
      (21 : ℚ) + 9 * mu + 0 - phi 7 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 7 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 7 ≤ 0 ∨
      (3 : ℚ) + 12 * mu + 0 - phi 7 ≤ 0 ∨
      (22 : ℚ) + 13 * mu + 0 - phi 7 ≤ 0 ∨
      (-9 : ℚ) + 14 * mu + 0 - phi 7 ≤ 0 ∨
      (10 : ℚ) + 15 * mu + 0 - phi 7 ≤ 0 ∨
      (4 : ℚ) + 16 * mu + 0 - phi 7 ≤ 0 ∨
      (-2 : ℚ) + 17 * mu + 0 - phi 7 ≤ 0 ∨
      (17 : ℚ) + 18 * mu + 0 - phi 7 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 7 ≤ 0 ∨
      (11 : ℚ) + 19 * mu + 0 - phi 7 ≤ 0 ∨
      (5 : ℚ) + 20 * mu + 0 - phi 7 ≤ 0 ∨
      (-1 : ℚ) + 21 * mu + 0 - phi 7 ≤ 0 ∨
      (-7 : ℚ) + 22 * mu + 0 - phi 7 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + phi 8 - phi 7 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + 0 - phi 7 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 7 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + 0 - phi 7 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 7 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + 0 - phi 7 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 7 ≤ 0)
    : mu ≤ 3 / 13 := by
  have hp54 :
      (21 : ℚ) + 9 * mu + 0 - phi 0 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 0 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 0 ≤ 0 ∨
      (4 : ℚ) + 16 * mu + 0 - phi 0 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 0 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 1 - phi 0 ≤ 0 := by
    rcases h54 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
  have hp71 :
      (2 : ℚ) + 8 * mu + 0 - phi 1 ≤ 0 ∨
      (21 : ℚ) + 9 * mu + phi 7 - phi 1 ≤ 0 ∨
      (-1 : ℚ) + 21 * mu + 0 - phi 1 ≤ 0 := by
    rcases h71 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  have hp111 :
      (21 : ℚ) + 9 * mu + 0 - phi 6 ≤ 0 ∨
      (15 : ℚ) + 10 * mu + 0 - phi 6 ≤ 0 ∨
      (9 : ℚ) + 11 * mu + 0 - phi 6 ≤ 0 ∨
      (3 : ℚ) + 12 * mu + 0 - phi 6 ≤ 0 ∨
      (-3 : ℚ) + 13 * mu + 0 - phi 6 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 6 ≤ 0 ∨
      (-7 : ℚ) + 22 * mu + 0 - phi 6 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + phi 8 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 6 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 6 - phi 6 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 6 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 6 ≤ 0 := by
    rcases h111 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))))))))
  have hp116 :
      (2 : ℚ) + 8 * mu + 0 - phi 7 ≤ 0 ∨
      (-9 : ℚ) + 14 * mu + 0 - phi 7 ≤ 0 ∨
      (-8 : ℚ) + 18 * mu + phi 1 - phi 7 ≤ 0 ∨
      (18 : ℚ) + 22 * mu + phi 8 - phi 7 ≤ 0 ∨
      (12 : ℚ) + 23 * mu + phi 5 - phi 7 ≤ 0 ∨
      (6 : ℚ) + 24 * mu + phi 6 - phi 7 ≤ 0 ∨
      (0 : ℚ) + 25 * mu + phi 7 - phi 7 ≤ 0 := by
    rcases h116 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))
  exact mu_le_of_pruned phi mu hmu hlo1 hlo5 hlo6 hlo7 hlo8
    hdeep0 hdeep1 hdeep6 hdeep7 hp54 hp71 hp111 hp116

end CollatzConjecture.MuBarrierCertificate
