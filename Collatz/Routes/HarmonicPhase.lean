import Collatz.Ledger.HarmonicPhaseBridge

/-!
# The stopped harmonic phase route

The exact shortcut reindexing and the two Cesàro annulus limits feed
`CollatzConjecture.collatz_of_phase_harmonic_bound_of_cesaro`. Together
with `CollatzConjecture.open_steps_of_collatz` this reaches both open
steps, so the route uses the same target as `Solution.lean`.

The intended parameter is the actual basin-one density. The route needs
positive predecessor mass for positive targets prime to three and the
ordinary and residue-two means of the actual phase mark. Its remaining
sign estimate is that the corrected harmonic balance of this mark is
eventually at most every positive error.

The odd-start version uses the class-one versus class-zero mean to
remove one boundary annulus. It asks for the same one-sided bound with
the signed contrast restricted to odd starts.
-/

#check CollatzConjecture.collatz_of_phase_harmonic_bound_of_cesaro
#check CollatzConjecture.collatz_of_phase_odd_harmonic_bound
#check CollatzConjecture.open_steps_of_collatz
