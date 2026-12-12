import Collatz.Community.Ledger.Row314DeepStableOwnOneCore
import Collatz.Community.Ledger.Row314StableOwnOneC420

namespace CollatzConjecture.Row314DeepStableOwnOne

private theorem previously_retained {rs} (h : Retained rs) : Row314StableOwnOne.Retained rs := by
  cases h with
  | book81_24 => exact .book81_24
  | book81_35 => exact .book81_35
  | book81_37 => exact .book81_37
  | book81_53 => exact .book81_53
  | book243_15 => exact .book243_15
  | book243_41 => exact .book243_41
  | book243_61 => exact .book243_61
  | book243_67 => exact .book243_67
  | book243_68 => exact .book243_68
  | book243_73 => exact .book243_73
  | book243_81 => exact .book243_81
  | book243_82 => exact .book243_82
  | book243_100 => exact .book243_100
  | book243_120 => exact .book243_120
  | book243_148 => exact .book243_148
  | book243_161 => exact .book243_161
  | book243_196 => exact .book243_196
  | book243_218 => exact .book243_218
  | book243_229 => exact .book243_229
  | book729_12 => exact .book729_12
  | book729_14 => exact .book729_14
  | book729_38 => exact .book729_38
  | book729_45 => exact .book729_45
  | book729_63 => exact .book729_63
  | book729_113 => exact .book729_113
  | book729_123 => exact .book729_123
  | book729_156 => exact .book729_156
  | book729_174 => exact .book729_174
  | book729_177 => exact .book729_177
  | book729_223 => exact .book729_223
  | book729_231 => exact .book729_231
  | book729_250 => exact .book729_250
  | book729_260 => exact .book729_260
  | book729_295 => exact .book729_295
  | book729_299 => exact .book729_299
  | book729_374 => exact .book729_374
  | book729_378 => exact .book729_378
  | book729_392 => exact .book729_392
  | book729_402 => exact .book729_402
  | book729_437 => exact .book729_437
  | book729_448 => exact .book729_448
  | book729_449 => exact .book729_449
  | book729_450 => exact .book729_450
  | book729_457 => exact .book729_457
  | book729_459 => exact .book729_459
  | book729_465 => exact .book729_465
  | book729_470 => exact .book729_470
  | book729_482 => exact .book729_482
  | book729_496 => exact .book729_496
  | book729_499 => exact .book729_499
  | book729_502 => exact .book729_502
  | book729_524 => exact .book729_524
  | book729_532 => exact .book729_532
  | book729_544 => exact .book729_544
  | book729_573 => exact .book729_573
  | book729_575 => exact .book729_575
  | book729_618 => exact .book729_618
  | book729_635 => exact .book729_635
  | book729_636 => exact .book729_636
  | book729_681 => exact .book729_681
  | book729_695 => exact .book729_695

theorem donor_subset_stable {b : ℕ} (known : Donors b) : Row314StableOwnOne.Donors b := by
  obtain ⟨five,rs,keep,t,mem,eqn⟩ := known
  exact ⟨five,rs,previously_retained keep,t,mem,eqn⟩

theorem donor_subset_c420 {b : ℕ} (known : Donors b) : Row314C420OwnOne.Donors b :=
  Row314StableOwnOne.donor_subset_c420 (donor_subset_stable known)

#print axioms donor_subset_stable
#print axioms donor_subset_c420
end CollatzConjecture.Row314DeepStableOwnOne
