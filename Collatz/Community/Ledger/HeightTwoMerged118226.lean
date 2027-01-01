/-!
First merged cylinders for 118/226 parents (n-7341de450b).

Standalone arithmetic core, no imports.  For
`C118 t = 118 + 288 * (61 + 64 * t)` both arms meet after 11 shortcut
steps at `2099 + 2187 * t`; for `C226 t = 226 + 288 * (228 + 256 * t)`
both arms meet after 13 steps at `1955 + 2187 * t`, for every `t`.

Plain significance: verification/formalization of the first merged
subcylinders found in n-7341de450b, not a new mechanism.  These are
thin slices (density 1/64 resp. 1/256 in k); merged density at depth
18 is only 14.43% (118) / 5.87% (226), so no whole class is closed
and no callback is discharged by this file alone.  Connecting
`Merged` to payment at a named rank is explicit hypothesis
(`paid_of_merged`), since catalogue definitions are ledger-heavy.
-/

namespace HeightTwoMerged118226

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C118 (t : Nat) : Nat := 118 + 288 * (61 + 64 * t)
def C226 (t : Nat) : Nat := 226 + 288 * (228 + 256 * t)

theorem c118_form (t : Nat) : C118 t = 17686 + 18432 * t := by
  unfold C118; omega

theorem c226_form (t : Nat) : C226 t = 65890 + 73728 * t := by
  unfold C226; omega

theorem c118_residue (t : Nat) : C118 t % 288 = 118 := by
  unfold C118; omega

theorem c226_residue (t : Nat) : C226 t % 288 = 226 := by
  unfold C226; omega

private theorem step_a118_1 (t : Nat) :
    T (17686 + 18432 * t) = 8843 + 9216 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a118_2 (t : Nat) :
    T (8843 + 9216 * t) = 13265 + 13824 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a118_3 (t : Nat) :
    T (13265 + 13824 * t) = 19898 + 20736 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a118_4 (t : Nat) :
    T (19898 + 20736 * t) = 9949 + 10368 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a118_5 (t : Nat) :
    T (9949 + 10368 * t) = 14924 + 15552 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a118_6 (t : Nat) :
    T (14924 + 15552 * t) = 7462 + 7776 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a118_7 (t : Nat) :
    T (7462 + 7776 * t) = 3731 + 3888 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a118_8 (t : Nat) :
    T (3731 + 3888 * t) = 5597 + 5832 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a118_9 (t : Nat) :
    T (5597 + 5832 * t) = 8396 + 8748 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a118_10 (t : Nat) :
    T (8396 + 8748 * t) = 4198 + 4374 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a118_11 (t : Nat) :
    T (4198 + 4374 * t) = 2099 + 2187 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_1 (t : Nat) :
    T (159173 + 165888 * t) = 238760 + 248832 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_b118_2 (t : Nat) :
    T (238760 + 248832 * t) = 119380 + 124416 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_3 (t : Nat) :
    T (119380 + 124416 * t) = 59690 + 62208 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_4 (t : Nat) :
    T (59690 + 62208 * t) = 29845 + 31104 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_5 (t : Nat) :
    T (29845 + 31104 * t) = 44768 + 46656 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_b118_6 (t : Nat) :
    T (44768 + 46656 * t) = 22384 + 23328 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_7 (t : Nat) :
    T (22384 + 23328 * t) = 11192 + 11664 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_8 (t : Nat) :
    T (11192 + 11664 * t) = 5596 + 5832 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_9 (t : Nat) :
    T (5596 + 5832 * t) = 2798 + 2916 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_10 (t : Nat) :
    T (2798 + 2916 * t) = 1399 + 1458 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b118_11 (t : Nat) :
    T (1399 + 1458 * t) = 2099 + 2187 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a226_1 (t : Nat) :
    T (65890 + 73728 * t) = 32945 + 36864 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_2 (t : Nat) :
    T (32945 + 36864 * t) = 49418 + 55296 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a226_3 (t : Nat) :
    T (49418 + 55296 * t) = 24709 + 27648 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_4 (t : Nat) :
    T (24709 + 27648 * t) = 37064 + 41472 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a226_5 (t : Nat) :
    T (37064 + 41472 * t) = 18532 + 20736 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_6 (t : Nat) :
    T (18532 + 20736 * t) = 9266 + 10368 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_7 (t : Nat) :
    T (9266 + 10368 * t) = 4633 + 5184 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_8 (t : Nat) :
    T (4633 + 5184 * t) = 6950 + 7776 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a226_9 (t : Nat) :
    T (6950 + 7776 * t) = 3475 + 3888 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_10 (t : Nat) :
    T (3475 + 3888 * t) = 5213 + 5832 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a226_11 (t : Nat) :
    T (5213 + 5832 * t) = 7820 + 8748 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_a226_12 (t : Nat) :
    T (7820 + 8748 * t) = 3910 + 4374 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_a226_13 (t : Nat) :
    T (3910 + 4374 * t) = 1955 + 2187 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_1 (t : Nat) :
    T (593009 + 663552 * t) = 889514 + 995328 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_b226_2 (t : Nat) :
    T (889514 + 995328 * t) = 444757 + 497664 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_3 (t : Nat) :
    T (444757 + 497664 * t) = 667136 + 746496 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_b226_4 (t : Nat) :
    T (667136 + 746496 * t) = 333568 + 373248 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_5 (t : Nat) :
    T (333568 + 373248 * t) = 166784 + 186624 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_6 (t : Nat) :
    T (166784 + 186624 * t) = 83392 + 93312 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_7 (t : Nat) :
    T (83392 + 93312 * t) = 41696 + 46656 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_8 (t : Nat) :
    T (41696 + 46656 * t) = 20848 + 23328 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_9 (t : Nat) :
    T (20848 + 23328 * t) = 10424 + 11664 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_10 (t : Nat) :
    T (10424 + 11664 * t) = 5212 + 5832 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_11 (t : Nat) :
    T (5212 + 5832 * t) = 2606 + 2916 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_12 (t : Nat) :
    T (2606 + 2916 * t) = 1303 + 1458 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_b226_13 (t : Nat) :
    T (1303 + 1458 * t) = 1955 + 2187 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem iter11_c118 (t : Nat) : iter 11 (17686 + 18432 * t) = 2099 + 2187 * t := by
  show iter 10 (T (17686 + 18432 * t)) = _
  rw [step_a118_1]
  show iter 9 (T (8843 + 9216 * t)) = _
  rw [step_a118_2]
  show iter 8 (T (13265 + 13824 * t)) = _
  rw [step_a118_3]
  show iter 7 (T (19898 + 20736 * t)) = _
  rw [step_a118_4]
  show iter 6 (T (9949 + 10368 * t)) = _
  rw [step_a118_5]
  show iter 5 (T (14924 + 15552 * t)) = _
  rw [step_a118_6]
  show iter 4 (T (7462 + 7776 * t)) = _
  rw [step_a118_7]
  show iter 3 (T (3731 + 3888 * t)) = _
  rw [step_a118_8]
  show iter 2 (T (5597 + 5832 * t)) = _
  rw [step_a118_9]
  show iter 1 (T (8396 + 8748 * t)) = _
  rw [step_a118_10]
  show iter 0 (T (4198 + 4374 * t)) = _
  rw [step_a118_11]
  rfl

theorem iter11_upper118 (t : Nat) : iter 11 (159173 + 165888 * t) = 2099 + 2187 * t := by
  show iter 10 (T (159173 + 165888 * t)) = _
  rw [step_b118_1]
  show iter 9 (T (238760 + 248832 * t)) = _
  rw [step_b118_2]
  show iter 8 (T (119380 + 124416 * t)) = _
  rw [step_b118_3]
  show iter 7 (T (59690 + 62208 * t)) = _
  rw [step_b118_4]
  show iter 6 (T (29845 + 31104 * t)) = _
  rw [step_b118_5]
  show iter 5 (T (44768 + 46656 * t)) = _
  rw [step_b118_6]
  show iter 4 (T (22384 + 23328 * t)) = _
  rw [step_b118_7]
  show iter 3 (T (11192 + 11664 * t)) = _
  rw [step_b118_8]
  show iter 2 (T (5596 + 5832 * t)) = _
  rw [step_b118_9]
  show iter 1 (T (2798 + 2916 * t)) = _
  rw [step_b118_10]
  show iter 0 (T (1399 + 1458 * t)) = _
  rw [step_b118_11]
  rfl

theorem iter13_c226 (t : Nat) : iter 13 (65890 + 73728 * t) = 1955 + 2187 * t := by
  show iter 12 (T (65890 + 73728 * t)) = _
  rw [step_a226_1]
  show iter 11 (T (32945 + 36864 * t)) = _
  rw [step_a226_2]
  show iter 10 (T (49418 + 55296 * t)) = _
  rw [step_a226_3]
  show iter 9 (T (24709 + 27648 * t)) = _
  rw [step_a226_4]
  show iter 8 (T (37064 + 41472 * t)) = _
  rw [step_a226_5]
  show iter 7 (T (18532 + 20736 * t)) = _
  rw [step_a226_6]
  show iter 6 (T (9266 + 10368 * t)) = _
  rw [step_a226_7]
  show iter 5 (T (4633 + 5184 * t)) = _
  rw [step_a226_8]
  show iter 4 (T (6950 + 7776 * t)) = _
  rw [step_a226_9]
  show iter 3 (T (3475 + 3888 * t)) = _
  rw [step_a226_10]
  show iter 2 (T (5213 + 5832 * t)) = _
  rw [step_a226_11]
  show iter 1 (T (7820 + 8748 * t)) = _
  rw [step_a226_12]
  show iter 0 (T (3910 + 4374 * t)) = _
  rw [step_a226_13]
  rfl

theorem iter13_upper226 (t : Nat) : iter 13 (593009 + 663552 * t) = 1955 + 2187 * t := by
  show iter 12 (T (593009 + 663552 * t)) = _
  rw [step_b226_1]
  show iter 11 (T (889514 + 995328 * t)) = _
  rw [step_b226_2]
  show iter 10 (T (444757 + 497664 * t)) = _
  rw [step_b226_3]
  show iter 9 (T (667136 + 746496 * t)) = _
  rw [step_b226_4]
  show iter 8 (T (333568 + 373248 * t)) = _
  rw [step_b226_5]
  show iter 7 (T (166784 + 186624 * t)) = _
  rw [step_b226_6]
  show iter 6 (T (83392 + 93312 * t)) = _
  rw [step_b226_7]
  show iter 5 (T (41696 + 46656 * t)) = _
  rw [step_b226_8]
  show iter 4 (T (20848 + 23328 * t)) = _
  rw [step_b226_9]
  show iter 3 (T (10424 + 11664 * t)) = _
  rw [step_b226_10]
  show iter 2 (T (5212 + 5832 * t)) = _
  rw [step_b226_11]
  show iter 1 (T (2606 + 2916 * t)) = _
  rw [step_b226_12]
  show iter 0 (T (1303 + 1458 * t)) = _
  rw [step_b226_13]
  rfl

/-- Both arms of the 118 cylinder meet at clock 11, for every `t`. -/
theorem merged118 (t : Nat) :
    iter 11 (C118 t) = iter 11 (9 * C118 t - 1) := by
  have h1 : 9 * C118 t - 1 = 159173 + 165888 * t := by
    rw [c118_form]; omega
  rw [h1, c118_form, iter11_c118, iter11_upper118]

/-- Both arms of the 226 cylinder meet at clock 13, for every `t`. -/
theorem merged226 (t : Nat) :
    iter 13 (C226 t) = iter 13 (9 * C226 t - 1) := by
  have h1 : 9 * C226 t - 1 = 593009 + 663552 * t := by
    rw [c226_form]; omega
  rw [h1, c226_form, iter13_c226, iter13_upper226]

/-- Merged in existential form, for rank-payment packaging. -/
theorem merged118_exists (t : Nat) :
    ∃ n, iter n (C118 t) = iter n (9 * C118 t - 1) :=
  ⟨11, merged118 t⟩

theorem merged226_exists (t : Nat) :
    ∃ n, iter n (C226 t) = iter n (9 * C226 t - 1) :=
  ⟨13, merged226 t⟩

/-- Payment packaging: merged parents are paid at any rank, with the
catalogue `Paid`/`Merged` link as explicit hypothesis. -/
theorem paid_of_merged {Paid : Nat → Prop} {c : Nat}
    (h : (∃ n, iter n c = iter n (9 * c - 1)) → Paid c)
    (hm : ∃ n, iter n c = iter n (9 * c - 1)) : Paid c :=
  h hm

theorem paid118_of_merged {Paid : Nat → Prop} (t : Nat)
    (h : ∀ c, (∃ n, iter n c = iter n (9 * c - 1)) → Paid c) :
    Paid (C118 t) :=
  paid_of_merged (h _) (merged118_exists t)

theorem paid226_of_merged {Paid : Nat → Prop} (t : Nat)
    (h : ∀ c, (∃ n, iter n c = iter n (9 * c - 1)) → Paid c) :
    Paid (C226 t) :=
  paid_of_merged (h _) (merged226_exists t)

end HeightTwoMerged118226
