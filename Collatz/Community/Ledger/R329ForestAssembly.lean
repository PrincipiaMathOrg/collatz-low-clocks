/- R329 forest assembly: all 32 residue groups compose to
   abstract PathAbs on the whole R=329 mod512 family
   (14405 leaves, 1885 helpers).  Catalogue admissibility is the
   bridge's job.  No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R329Cover00
import Collatz.Community.Ledger.R329Cover01
import Collatz.Community.Ledger.R329Cover02
import Collatz.Community.Ledger.R329Cover03
import Collatz.Community.Ledger.R329Cover04
import Collatz.Community.Ledger.R329Cover05
import Collatz.Community.Ledger.R329Cover06
import Collatz.Community.Ledger.R329Cover07
import Collatz.Community.Ledger.R329Cover08
import Collatz.Community.Ledger.R329Cover09
import Collatz.Community.Ledger.R329Cover10
import Collatz.Community.Ledger.R329Cover11
import Collatz.Community.Ledger.R329Cover12
import Collatz.Community.Ledger.R329Cover13
import Collatz.Community.Ledger.R329Cover14
import Collatz.Community.Ledger.R329Cover15
import Collatz.Community.Ledger.R329Cover16
import Collatz.Community.Ledger.R329Cover17
import Collatz.Community.Ledger.R329Cover18
import Collatz.Community.Ledger.R329Cover19
import Collatz.Community.Ledger.R329Cover20
import Collatz.Community.Ledger.R329Cover21
import Collatz.Community.Ledger.R329Cover22
import Collatz.Community.Ledger.R329Cover23
import Collatz.Community.Ledger.R329Cover24
import Collatz.Community.Ledger.R329Cover25
import Collatz.Community.Ledger.R329Cover26
import Collatz.Community.Ledger.R329Cover27
import Collatz.Community.Ledger.R329Cover28
import Collatz.Community.Ledger.R329Cover29
import Collatz.Community.Ledger.R329Cover30
import Collatz.Community.Ledger.R329Cover31

namespace R329Forest

theorem path_all {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z) (z : Nat) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  have hdisj : z % 32 = 0 ∨
      z % 32 = 1 ∨
      z % 32 = 2 ∨
      z % 32 = 3 ∨
      z % 32 = 4 ∨
      z % 32 = 5 ∨
      z % 32 = 6 ∨
      z % 32 = 7 ∨
      z % 32 = 8 ∨
      z % 32 = 9 ∨
      z % 32 = 10 ∨
      z % 32 = 11 ∨
      z % 32 = 12 ∨
      z % 32 = 13 ∨
      z % 32 = 14 ∨
      z % 32 = 15 ∨
      z % 32 = 16 ∨
      z % 32 = 17 ∨
      z % 32 = 18 ∨
      z % 32 = 19 ∨
      z % 32 = 20 ∨
      z % 32 = 21 ∨
      z % 32 = 22 ∨
      z % 32 = 23 ∨
      z % 32 = 24 ∨
      z % 32 = 25 ∨
      z % 32 = 26 ∨
      z % 32 = 27 ∨
      z % 32 = 28 ∨
      z % 32 = 29 ∨
      z % 32 = 30 ∨
      z % 32 = 31 := by omega
  rcases hdisj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact path_all_group00 hadm z (by omega)
  · exact path_all_group01 hadm z (by omega)
  · exact path_all_group02 hadm z (by omega)
  · exact path_all_group03 hadm z (by omega)
  · exact path_all_group04 hadm z (by omega)
  · exact path_all_group05 hadm z (by omega)
  · exact path_all_group06 hadm z (by omega)
  · exact path_all_group07 hadm z (by omega)
  · exact path_all_group08 hadm z (by omega)
  · exact path_all_group09 hadm z (by omega)
  · exact path_all_group10 hadm z (by omega)
  · exact path_all_group11 hadm z (by omega)
  · exact path_all_group12 hadm z (by omega)
  · exact path_all_group13 hadm z (by omega)
  · exact path_all_group14 hadm z (by omega)
  · exact path_all_group15 hadm z (by omega)
  · exact path_all_group16 hadm z (by omega)
  · exact path_all_group17 hadm z (by omega)
  · exact path_all_group18 hadm z (by omega)
  · exact path_all_group19 hadm z (by omega)
  · exact path_all_group20 hadm z (by omega)
  · exact path_all_group21 hadm z (by omega)
  · exact path_all_group22 hadm z (by omega)
  · exact path_all_group23 hadm z (by omega)
  · exact path_all_group24 hadm z (by omega)
  · exact path_all_group25 hadm z (by omega)
  · exact path_all_group26 hadm z (by omega)
  · exact path_all_group27 hadm z (by omega)
  · exact path_all_group28 hadm z (by omega)
  · exact path_all_group29 hadm z (by omega)
  · exact path_all_group30 hadm z (by omega)
  · exact path_all_group31 hadm z (by omega)

#print axioms path_all

end R329Forest
