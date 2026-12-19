/-!
Matched H=6 example contacts (n-e4694788c5, think-f20e71c9786d).

Standalone, no imports. `T` is the shortcut Collatz map.
For the four complement representatives l0 = 4, 46, 53, 59 with
B = 10 + 104976*l0, helpers c1, c2 < B, c_i = 10 mod 144, and
lower / upper / middle contacts at the stated clocks.
Census arithmetic 20/52/79 of 80 (clocks 32/48/96) with the
enumeration as explicit hypothesis.

Plain significance: verification/formalization of representative
matched contacts, not a new mechanism. Contacts are descent
contacts (helper meets already-descended arm); no affine class,
no density bound, no callback discharged. Paid/price/splice link
is explicit hypothesis (`paid_of_contacts`).
-/

namespace MatchedH6ExampleContacts

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def B (l0 : Nat) : Nat := 10 + 104976 * l0

/-- l0 = 4: B = 419914, c1 = 21034, c2 = 177130. -/
theorem ex4_lt : 21034 < B 4 ∧ 177130 < B 4 := by unfold B; omega
theorem ex4_res : 21034 % 144 = 10 ∧ 177130 % 144 = 10 := by decide
theorem ex4_lower : iter 30 21034 = iter 47 (B 4) := by decide +kernel
theorem ex4_upper : iter 36 (9 * 177130 - 1) = iter 42 (9 * B 4 - 1) := by decide +kernel
theorem ex4_middle : iter 37 (9 * 21034 - 1) = iter 48 177130 := by decide +kernel

/-- l0 = 46: B = 4828906, c1 = 2890, c2 = 1289242. -/
theorem ex46_lt : 2890 < B 46 ∧ 1289242 < B 46 := by unfold B; omega
theorem ex46_res : 2890 % 144 = 10 ∧ 1289242 % 144 = 10 := by decide
theorem ex46_lower : iter 4 2890 = iter 48 (B 46) := by decide +kernel
theorem ex46_upper : iter 29 (9 * 1289242 - 1) = iter 42 (9 * B 46 - 1) := by decide +kernel
theorem ex46_middle : iter 28 (9 * 2890 - 1) = iter 40 1289242 := by decide +kernel

/-- l0 = 53: B = 5563738, c1 = 139258, c2 = 521578. -/
theorem ex53_lt : 139258 < B 53 ∧ 521578 < B 53 := by unfold B; omega
theorem ex53_res : 139258 % 144 = 10 ∧ 521578 % 144 = 10 := by decide
theorem ex53_lower : iter 15 139258 = iter 33 (B 53) := by decide +kernel
theorem ex53_upper : iter 43 (9 * 521578 - 1) = iter 48 (9 * B 53 - 1) := by decide +kernel
theorem ex53_middle : iter 48 (9 * 139258 - 1) = iter 26 521578 := by decide +kernel

/-- l0 = 59: B = 6193594, c1 = 65386, c2 = 163306. -/
theorem ex59_lt : 65386 < B 59 ∧ 163306 < B 59 := by unfold B; omega
theorem ex59_res : 65386 % 144 = 10 ∧ 163306 % 144 = 10 := by decide
theorem ex59_lower : iter 9 65386 = iter 33 (B 59) := by decide +kernel
theorem ex59_upper : iter 34 (9 * 163306 - 1) = iter 44 (9 * B 59 - 1) := by decide +kernel
theorem ex59_middle : iter 24 (9 * 65386 - 1) = iter 38 163306 := by decide +kernel

/-- Census arithmetic: matched counts at clocks 32/48/96 of the
80 complement representatives l0 <= 120, cross-multiplied. -/
theorem census32 : 20 * 4 = 80 := by decide
theorem census48 : 65 * 80 = 52 * 100 ∧ 52 < 80 := by decide
theorem census96 : 79 + 1 = 80 := by decide

/-- Census packaging with enumeration as explicit hypothesis:
counts (matched32, matched48, matched96) = (20, 52, 79) of 80. -/
theorem census_of_enumeration {m32 m48 m96 : Nat}
    (h32 : m32 = 20) (h48 : m48 = 52) (h96 : m96 = 79) :
    m32 < m48 ∧ m48 < m96 ∧ m96 < 80 := by subst h32; subst h48; subst h96; omega

/-- Paid/price/splice link as explicit hypothesis: contacts alone
do not pay; a catalogue implication must supply price/splice. -/
theorem paid_of_contacts {Paid : Nat -> Prop}
    (h : (21034 < B 4 ∧ 177130 < B 4) ->
      iter 30 21034 = iter 47 (B 4) ->
      iter 36 (9 * 177130 - 1) = iter 42 (9 * B 4 - 1) ->
      iter 37 (9 * 21034 - 1) = iter 48 177130 -> Paid (B 4)) :
    Paid (B 4) :=
  h ex4_lt ex4_lower ex4_upper ex4_middle

end MatchedH6ExampleContacts
