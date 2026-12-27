import Collatz.Community.Ledger.MersenneCrossed52CountCore

/- Crossed 52 percent Mersenne table, CRT realization
   slice (lean-e357e8803121), deepening
   MersenneCrossed52CountCore: the realizing family
   t = 184683593728 r + 66318654825 (l + 32768 h) +
   260919263232 q satisfies t mod 243 = r mod 243 and
   (729 t) mod 32768 = l mod 32768 for all r l h q, from
   the exact coefficient congruences. NOT established:
   certificates, Q(c(9s)) filtering, B(9s)
   identification, cofactor paths, floor quotient
   identification. Collatz is not proved. -/

namespace MersenneCrossed52CrtCore

/-- Coefficient congruences modulo 243. -/
theorem coeff_mod_243 :
    184683593728 % 243 = 1 ∧ 66318654825 % 243 = 0 ∧
    260919263232 % 243 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Coefficient congruences for 729 * t modulo 32768. -/
theorem coeff_mod_32768 :
    (729 * 184683593728) % 32768 = 0 ∧
    (729 * 66318654825) % 32768 = 1 ∧
    (729 * 260919263232) % 32768 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Realizing family hits the prescribed ternary class. -/
theorem t_mod_243 (r l h q : ℕ) :
    (184683593728 * r + 66318654825 * (l + 32768 * h) +
      260919263232 * q) % 243 = r % 243 := by
  have h1 : 184683593728 % 243 = 1 := by norm_num
  have h2 : 66318654825 % 243 = 0 := by norm_num
  have h3 : 260919263232 % 243 = 0 := by norm_num
  omega

/-- Realizing family hits the prescribed low binary address
    of s = 729 t. -/
theorem s_mod_32768 (r l h q : ℕ) :
    (729 * (184683593728 * r +
      66318654825 * (l + 32768 * h) +
      260919263232 * q)) % 32768 = l % 32768 := by
  have h1 : (729 * 184683593728) % 32768 = 0 := by norm_num
  have h2 : (729 * 66318654825) % 32768 = 1 := by norm_num
  have h3 : (729 * 260919263232) % 32768 = 0 := by norm_num
  have h4 : (729 * 66318654825 * 32768) % 32768 = 0 := by
    norm_num
  omega

/-- Package: both realization congruences, all r l h q. -/
theorem crt_package (r l h q : ℕ) :
    (184683593728 * r + 66318654825 * (l + 32768 * h) +
        260919263232 * q) % 243 = r % 243 ∧
    (729 * (184683593728 * r +
        66318654825 * (l + 32768 * h) +
        260919263232 * q)) % 32768 = l % 32768 :=
  ⟨t_mod_243 r l h q, s_mod_32768 r l h q⟩

end MersenneCrossed52CrtCore
