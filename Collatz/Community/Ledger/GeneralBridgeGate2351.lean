/-! General bridge compatibility density + gate2351 m14 instance
(lean-cb1c28a4dc84), after think-f52a6742919c (findings
n-1aa85bed59), building on tcejvan19's sparse gates.

Plain significance: verification/formalization, not a new mechanism.
General bridge words (m<=24) give exact H=6 union density
1.67086e-5 in l0, 2.3x the tower-bridge bound <=7.4e-6, but still
thin slicing vs exact v3=6 class density 2/3.  Explicit non-tower
instance: gate2351 (n=19,o=9), bridge m=14, a=1961, o'=12,
ta=63665, period 3^15 in l0, representative l0=5480044,
v=3280613605, T^19 Z = 9B-1, T^14 (9c-1) = Z, 81c<78B.
Enumeration counts (177,347 compatible pairs, density sum
1.17331e-4, union 1.67086e-5) enter only as explicit hypotheses
of `census_of_enumeration`.  No callback discharged alone;
splice inputs oor/S/PairSmall-or-cash/Qc remain explicit. -/

namespace GeneralBridgeGate2351

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def buyer (k : Nat) : Nat := 10 + 144 * k

/-- Compatibility period exponent: period = 3^max(0, O-6),
O = o + o' total odd steps (gate + bridge). -/
def periodExp (o op : Nat) : Nat := (o + op) - 6

theorem periodExp_gate2351 : periodExp 9 12 = 15 := rfl

theorem period_gate2351 : 3 ^ periodExp 9 12 = 14348907 := by decide

/-- Density of one compatible class is 3^-periodExp in cross form:
period * density numerator = 1 class per period.  For the instance
one class per 14,348,907 values of l0. -/
theorem density_instance : 14348907 * 1 = 3 ^ 15 := by decide

/-- Bridge cylinder residue: a = 1961 = 9 mod 16 (forced since
9c-1 = 89 + 1296v). -/
theorem a_mod16 : 1961 % 16 = 9 := rfl

/-- Bridge endpoint ta = T^14 a. -/
theorem ta_eq : iter 14 1961 = 63665 := by decide

/-- t for the representative: 89 + 1296v = a + 2^14 * t. -/
theorem t_eq : 89 + 1296 * 3280613605 = 1961 + 16384 * 259501662 := by
  decide

/-- t mod 81 congruence: 2^(m-4) * t = (89-a)/16 (mod 81), m=14. -/
theorem t_mod81 : (2 ^ 10 * 259501662) % 81 = 45 := by decide

theorem t_mod81_val : 259501662 % 81 = 18 := rfl

/-- Compatibility equation ta + 3^o' * t = Z0 + S * l0 with
Z0 = 2351, S = 2^23 * 3 = 25165824, o' = 12. -/
theorem compat_eq :
    63665 + 3 ^ 12 * 259501662 = 2351 + 25165824 * 5480044 := by decide

theorem l0_mod3 : 5480044 % 3 = 1 := rfl

/-- Gate contact at the representative: T^19 Z = 9B - 1,
k = 729 * l0, B = buyer k. -/
theorem gate_contact :
    iter 19 (2351 + 25165824 * 5480044) =
      9 * buyer (729 * 5480044) - 1 := by decide

/-- Bridge contact: T^14 (9c - 1) = Z, c = buyer v. -/
theorem bridge_contact :
    iter 14 (9 * buyer 3280613605 - 1) =
      2351 + 25165824 * 5480044 := by decide

/-- Small78/81 at the representative. -/
theorem small : 81 * buyer 3280613605 < 78 * buyer (729 * 5480044) := by
  decide

theorem c_lt_B : buyer 3280613605 < buyer (729 * 5480044) := by decide

/-- Census arithmetic, enumeration as explicit hypotheses.
Scaled by 10^10: union density numerator 167086
(= 1.67086e-5), tower bound 74000 (= 7.4e-6), class 2/3.
Union exceeds tower bound but is a tiny fraction of the class:
167086 * 3 < 2 * 10^10 and 167086 * 10000 < 2 * 10^10 * 3 / 3,
i.e. union/class < 2.6e-5 in cross form below. -/
theorem census_of_enumeration
    (pairs unionNum : Nat)
    (hpairs : pairs = 177347)
    (hunion : unionNum = 167086) :
    pairs = 177347 ∧
    74000 < unionNum ∧
    unionNum * 3 < 2 * 10 ^ 10 ∧
    unionNum * 100000 < 26 * (2 * 10 ^ 10 / 3) := by
  refine ⟨hpairs, by omega, by omega, by omega⟩

/-- Abstract splice packaging: Paid-type conclusion only from
explicit splice inputs (oor/S/PairSmall-or-cash/Qc packaged as
`inputs`) plus the catalogue implication. -/
theorem splice_of_inputs {P Q : Prop} (inputs : P) (impl : P -> Q) : Q :=
  impl inputs

end GeneralBridgeGate2351

#print axioms GeneralBridgeGate2351.gate_contact
#print axioms GeneralBridgeGate2351.bridge_contact
#print axioms GeneralBridgeGate2351.census_of_enumeration
