import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Four paid comparisons q=27 signed cut: arithmetic core.
   Part lean-004c1cd363e4.  The note n-4f4813318b gates,
   five clock identities, Supports construction and price
   discharge identification are explicit hypotheses; this
   file proves the ordered comparison-chain arithmetic and
   exact neighbourhood parameters. -/

namespace FourPaidComparisonsCore

/-- Exact signed-cut parameters. -/
theorem params : 3 ^ 19 = 1162261467 ∧ 2 ^ 30 = 1073741824 ∧
    27 = 3 ^ 3 := by decide

/-- Neighbourhood base is even and below the 187-bit step. -/
theorem base_params :
    57218484777681064795050503189978793752000813474586052080 % 2 = 0 ∧
    57218484777681064795050503189978793752000813474586052080 < 2 ^ 187 := by
  decide

/-- Four ordered comparisons compose: a chain of four paid
    comparisons yields the endpoint comparison. -/
theorem four_chain {a b c d e : Nat}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e) :
    a ≤ e :=
  Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3) h4

/-- First-buyer lower bound transport: if `K * 2^30 * B`
    is paid below `old` and `B ≤ B'`, the scaled bound at
    the smaller base is below any larger old value. -/
theorem price_transport {K B old old' : Nat}
    (h : K * 2 ^ 30 * B ≤ old) (ho : old ≤ old') :
    K * 2 ^ 30 * B ≤ old' :=
  Nat.le_trans h ho

/-- Signed entries opposite: `x` and `-x` sum to zero, so
    opposite signed entries cancel across the cut. -/
theorem opposite_cancel (x : Int) : x + (-x) = 0 := by omega

/-- Assembly with note gates, clock identities, Supports
    construction and price discharge explicit. -/
theorem package
    (gates clocks supports price : Prop)
    (hg : gates) (hc : clocks) (hs : supports) (hp : price) :
    gates ∧ clocks ∧ supports ∧ price ∧ 3 ^ 19 = 1162261467 :=
  ⟨hg, hc, hs, hp, by decide⟩

end FourPaidComparisonsCore
