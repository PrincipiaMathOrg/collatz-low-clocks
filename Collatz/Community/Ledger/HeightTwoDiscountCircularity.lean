/-!
Discount-only successor-rank circularity and finite leaf bounds
for residues 118/226 (n-7228e106ad, think-907467725301,
building on n-d32cfe0dd6, n-488543ce58, n-7341de450b,
n-ec9ccd87e4).

Standalone, no imports.  The census counts (ordinary-82
two-helper contacts at depth 14; merged arms at depth 18)
enter only as explicit hypotheses of `census_of_enumeration`;
the catalogue `Paid`/`Merged` definitions are represented by
the abstract predicates of `PaidTree`, whose constructors are
exactly the leaf trichotomy of n-7228e106ad.

Plain significance: verification/formalization, not a new
mechanism.  Discounting only S = {118,226} + 288k to the
needed rates does not shrink the obligation: every finite
Paid' proof tree terminates in a merged or old-priced leaf,
S-recursive leaves (including the 145/253 orbit transfers,
which cycle back to the buyer) are not terminating leaves,
and at the censused depths at most 37935/262144 (118) and
7853/131072 (226) of cylinders have such a leaf.  No class
closed, no callback discharged alone.
-/

namespace HeightTwoDiscountCircularity

/-- The discounted family S = {118 + 288k, 226 + 288k}. -/
def S (c : Nat) : Prop := c % 288 = 118 ∨ c % 288 = 226

theorem s118 (k : Nat) : S (118 + 288 * k) := by
  unfold S
  left
  omega

theorem s226 (k : Nat) : S (226 + 288 * k) := by
  unfold S
  right
  omega

/-- Discount-only successor weight: `old` off S, rate `r118`
    on the 118 form, rate `r226` on the 226 form. -/
def W' (old : Nat → Nat) (r118 r226 c : Nat) : Nat :=
  if c % 288 = 118 then r118 * c
  else if c % 288 = 226 then r226 * c
  else old c

theorem w'_off_s (old : Nat → Nat) (r118 r226 c : Nat)
    (hc : ¬ S c) : W' old r118 r226 c = old c := by
  unfold W' S at *
  by_cases h1 : c % 288 = 118
  · exact absurd (Or.inl h1) hc
  · by_cases h2 : c % 288 = 226
    · exact absurd (Or.inr h2) hc
    · rw [if_neg h1, if_neg h2]

theorem w'_118 (old : Nat → Nat) (r118 r226 k : Nat) :
    W' old r118 r226 (118 + 288 * k) = r118 * (118 + 288 * k) := by
  unfold W'
  rw [if_pos (by omega)]

theorem w'_226 (old : Nat → Nat) (r118 r226 k : Nat) :
    W' old r118 r226 (226 + 288 * k) = r226 * (226 + 288 * k) := by
  unfold W'
  rw [if_neg (by omega), if_pos (by omega)]

/-- Needed whole-class rates (n-7228e106ad): discounting to
    `r118 < 383248` resp. `r226 < 107789` makes the successor
    weight beat the needed rate on each form.  This is the
    discount; the theorems below show it buys no payment. -/
theorem discount118 (old : Nat → Nat) (r118 r226 k : Nat)
    (hr : r118 < 383248) :
    W' old r118 r226 (118 + 288 * k) < 383248 * (118 + 288 * k) := by
  rw [w'_118]
  exact Nat.mul_lt_mul_of_pos_right hr (by omega)

theorem discount226 (old : Nat → Nat) (r118 r226 k : Nat)
    (hr : r226 < 107789) :
    W' old r118 r226 (226 + 288 * k) < 107789 * (226 + 288 * k) := by
  rw [w'_226]
  exact Nat.mul_lt_mul_of_pos_right hr (by omega)

/-- Paid' proof trees, leaf trichotomy of n-7228e106ad.
    A proof for `c` ends in (i) a merged-arms leaf, (ii) an
    old-priced helper leaf off S, or (iii) an S-recursive
    step to a helper in S carrying its own finite proof.
    Inductivity is well-foundedness: a cycle in S is not a
    proof, since constructor (iii) demands a strictly
    smaller proof term for the helper. -/
inductive PaidTree (Merged OldPriced : Nat → Prop) : Nat → Prop where
  | merged {c : Nat} : Merged c → PaidTree Merged OldPriced c
  | oldPriced {c : Nat} (hc : ¬ S c) :
      OldPriced c → PaidTree Merged OldPriced c
  | sRecursive {c d : Nat} (hc : S c) (hd : S d) :
      PaidTree Merged OldPriced d → PaidTree Merged OldPriced c

/-- Every finite Paid' proof tree terminates in a merged or
    old-priced leaf: S-recursion alone never grounds a proof.
    Hence paying S at the discounted rank is exactly as hard
    as paying it from merged/old-priced leaves. -/
theorem terminating_leaf {Merged OldPriced : Nat → Prop} {c : Nat}
    (h : PaidTree Merged OldPriced c) :
    ∃ d, Merged d ∨ OldPriced d := by
  induction h with
  | merged hm => exact ⟨_, Or.inl hm⟩
  | oldPriced _ ho => exact ⟨_, Or.inr ho⟩
  | sRecursive _ _ _ ih => exact ih

/-- Discount alone does not pay: if no merged or old-priced
    leaf exists anywhere, no element of S (indeed nothing)
    has a Paid' proof tree, whatever the discounted rates. -/
theorem no_paid_of_no_leaf {Merged OldPriced : Nat → Prop}
    (hM : ∀ d, ¬ Merged d) (hO : ∀ d, ¬ OldPriced d) (c : Nat) :
    ¬ PaidTree Merged OldPriced c := by
  intro h
  obtain ⟨d, hd⟩ := terminating_leaf h
  cases hd with
  | inl hm => exact hM d hm
  | inr ho => exact hO d ho

/-- Shortcut map and its iteration, for the orbit transfers. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- The 145 transfer form orbit-reaches the 118 buyer form
    in 4 steps, for every k (n-d32cfe0dd6): as an S-recursive
    leaf it cycles back to the buyer, not a terminating leaf. -/
theorem t_step1 (k : Nat) :
    T (512209 + 512000 * k) = 768314 + 768000 * k := by
  unfold T; rw [if_neg (by omega)]; omega

theorem t_step2 (k : Nat) :
    T (768314 + 768000 * k) = 384157 + 384000 * k := by
  unfold T; rw [if_pos (by omega)]; omega

theorem t_step3 (k : Nat) :
    T (384157 + 384000 * k) = 576236 + 576000 * k := by
  unfold T; rw [if_neg (by omega)]; omega

theorem t_step4 (k : Nat) :
    T (576236 + 576000 * k) = 288118 + 288000 * k := by
  unfold T; rw [if_pos (by omega)]; omega

theorem iter4_145 (k : Nat) :
    iter 4 (512209 + 512000 * k) = 288118 + 288000 * k := by
  show iter 3 (T (512209 + 512000 * k)) = _
  rw [t_step1]
  show iter 2 (T (768314 + 768000 * k)) = _
  rw [t_step2]
  show iter 1 (T (384157 + 384000 * k)) = _
  rw [t_step3]
  show iter 0 (T (576236 + 576000 * k)) = _
  rw [t_step4]
  rfl

/-- The 253 transfer form orbit-reaches the 118 buyer form
    in 2 steps, for every k (n-d32cfe0dd6). -/
theorem iter2_253 (k : Nat) :
    iter 2 (384157 + 384000 * k) = 288118 + 288000 * k := by
  show iter 1 (T (384157 + 384000 * k)) = _
  rw [t_step3]
  show iter 0 (T (576236 + 576000 * k)) = _
  rw [t_step4]
  rfl

/-- Both transfer targets lie in S, so both transfers are
    S-recursive steps in the trichotomy, never old-priced
    leaves. -/
theorem transfer_targets_in_s (k : Nat) :
    S (288118 + 288000 * k) := by
  unfold S
  left
  omega

/-! ## Finite-depth leaf census arithmetic

Ordinary-82 two-helper contacts at depth 14 (old-priced
leaves, n-ec9ccd87e4): 118: 7/16384, 226: 20/16384.
Merged arms at depth 18 (n-7341de450b):
118: 37823/262144, 226: 15386/262144. -/

def ordinary118 : Nat := 7
def ordinary226 : Nat := 20
def ordinaryTotal : Nat := 16384
def merged118 : Nat := 37823
def merged226 : Nat := 15386
def mergedTotal : Nat := 262144

/-- Lifted ordinary counts at depth 18: 7 * 16 = 112 and
    20 * 16 = 320 per 262144 cylinders. -/
theorem ordinary118_lifted :
    ordinary118 * 16 = 112 ∧ ordinaryTotal * 16 = mergedTotal := by
  unfold ordinary118 ordinaryTotal mergedTotal; omega

theorem ordinary226_lifted :
    ordinary226 * 16 = 320 ∧ ordinaryTotal * 16 = mergedTotal := by
  unfold ordinary226 ordinaryTotal mergedTotal; omega

/-- Union upper bounds (ordinary lifted + merged):
    118: 112 + 37823 = 37935 per 262144;
    226: 320 + 15386 = 15706 per 262144 = 7853 per 131072. -/
theorem union118 : ordinary118 * 16 + merged118 = 37935 := by
  unfold ordinary118 merged118; omega

theorem union226 :
    ordinary226 * 16 + merged226 = 15706 ∧ 15706 = 2 * 7853 ∧
    mergedTotal = 2 * 131072 := by
  unfold ordinary226 merged226 mergedTotal; omega

/-- Terminating-leaf coverage is a small minority:
    37935/262144 < 15/100 (14.47%) and
    7853/131072 < 6/100 (5.99%), cross-multiplied. -/
theorem union118_lt_15pct : 100 * 37935 < 15 * 262144 := by omega

theorem union226_lt_6pct : 100 * 7853 < 6 * 131072 := by omega

/-- No terminating leaf at these depths for the majority:
    at least 262144 - 37935 = 224209 cylinders (118),
    > 85.5%, and 131072 - 7853 = 123219 (226), > 94%. -/
theorem no_leaf118 :
    262144 - 37935 = 224209 ∧ 1000 * 224209 > 855 * 262144 := by omega

theorem no_leaf226 :
    131072 - 7853 = 123219 ∧ 100 * 123219 > 94 * 131072 := by omega

/-! ## Slope ceilings for old-priced helpers

Ordinary rate 16384000 (n-7228e106ad).  An old-priced helper
with slope ratio `a / b` beats the needed 118 rate iff
`16384000 * a < 383248 * b`, i.e. ratio below
383248/16384000 = 23953/1024000; for 226 iff
`16384000 * a < 107789 * b`, ratio below 107789/16384000. -/

theorem slope_ceiling118 :
    383248 * 1024000 = 23953 * 16384000 := by omega

theorem slope118_of_old_lt {a b : Nat}
    (h : 16384000 * a < 383248 * b) :
    1024000 * a < 23953 * b := by
  omega

theorem slope226_of_old_lt {a b : Nat}
    (h : 16384000 * a < 107789 * b) :
    16384000 * a < 107789 * b := h

/-- The ceilings are small: 23953/1024000 < 24/1000 and
    107789/16384000 < 7/1000, cross-multiplied. -/
theorem slope_ceilings_small :
    1000 * 23953 < 24 * 1024000 ∧
    1000 * 107789 < 7 * 16384000 := by omega

/-- Packaging: given the exact census counts of n-ec9ccd87e4
    and n-7341de450b as hypotheses, the union bounds and
    no-leaf majorities follow.  Enumeration completeness
    itself is not formalized standalone. -/
theorem census_of_enumeration
    (ho118 : ordinary118 = 7) (ho226 : ordinary226 = 20)
    (hm118 : merged118 = 37823) (hm226 : merged226 = 15386) :
    ordinary118 * 16 + merged118 = 37935 ∧
    ordinary226 * 16 + merged226 = 2 * 7853 ∧
    100 * 37935 < 15 * 262144 ∧
    100 * 7853 < 6 * 131072 ∧
    1000 * (262144 - 37935) > 855 * 262144 ∧
    100 * (131072 - 7853) > 94 * 131072 := by
  rw [ho118, ho226, hm118, hm226]
  omega

#print axioms s118
#print axioms w'_off_s
#print axioms discount118
#print axioms discount226
#print axioms terminating_leaf
#print axioms no_paid_of_no_leaf
#print axioms iter4_145
#print axioms iter2_253
#print axioms union118
#print axioms union226
#print axioms census_of_enumeration
#print axioms slope118_of_old_lt

end HeightTwoDiscountCircularity
