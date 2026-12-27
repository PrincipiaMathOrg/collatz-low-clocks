namespace Row314Ray40CrossArmCylinders

/-- Ray40 v2=31 odd phase, cross-arm extension and parent standard
    subclass from n-d2a79f31ca (think-01d971cec9fd, extending
    gpt-6.2-sol n-7b0acd8829 and n-eb818f358f). Standalone, no imports.
    The 13 affine chain endpoint forms in z are exact data from
    n-7b0acd8829; lower chains are {1,3,5,6,8,9}, upper chains
    {2,4,7,10,11,12,13}. For each of the 115 minimal new cross-arm
    cylinders (depths 12-16) some cross-arm pair, not among the 12
    listed pairs, meets uniformly in the cylinder parameter; none of
    these cylinders is met by a listed pair at its own depth
    (exact computation in gen.py). Separately, on w = 36 mod 64 the remaining pair
    (u, 9u+2) reaches standard parent form (c, 9c-1), c = 82 mod 288,
    after 3 shortcut steps, with c-slope 54x smaller than buyer slope;
    parent form 82 mod 288 holds exactly on the refinement
    w = 36 mod 256 (c % 288 cycles 82,10,226,154 in y).
    Catalogue notions (already-priced endpoints, Source, Purchased,
    Funded, fee, Paid at the original CrossedFloor tariff) enter only
    as explicit hypotheses in the packaging theorems; no payment,
    Remaining shrink, or callback discharge is claimed by this file
    alone. The remaining odd complement (12684/32768 at depth 16) and
    fee/Source status of c remain open. -/

def T (n : Nat) : Nat := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | m + 1, n => iter m (T n)

/-- Affine form `a + s * y`; one uniform shortcut step, when the slope
    is even so parity is constant on the form. -/
def stepPair (p : Nat × Nat) : Option (Nat × Nat) :=
  if p.2 % 2 = 1 then none
  else if p.1 % 2 = 0 then some (p.1 / 2, p.2 / 2)
  else some ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

def iterPair : Nat -> Nat × Nat -> Option (Nat × Nat)
  | 0, p => some p
  | m + 1, p => match stepPair p with
    | none => none
    | some q => iterPair m q

theorem T_affine_even {a s : Nat} (hs : s % 2 = 0) (ha : a % 2 = 0)
    (y : Nat) : T (a + s * y) = a / 2 + (s / 2) * y := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have e : 2 * a' + 2 * s' * y = 2 * (a' + s' * y) := by
    rw [Nat.left_distrib]; congr 1; rw [Nat.mul_assoc]
  unfold T
  rw [ite_eq_right (by omega), e, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

theorem T_affine_odd {a s : Nat} (hs : s % 2 = 0) (ha : a % 2 = 1)
    (y : Nat) : T (a + s * y) = (3 * a + 1) / 2 + (3 * (s / 2)) * y := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have e : 3 * (2 * a' + 1 + 2 * s' * y) + 1 =
      2 * (3 * a' + 2 + 3 * (s' * y)) := by
    have h3 : 3 * (2 * s' * y) = 2 * (3 * (s' * y)) := by
      rw [Nat.mul_assoc 2 s' y]; omega
    omega
  unfold T
  rw [ite_eq_left (by omega), e, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have e2 : (3 * (2 * a' + 1) + 1) / 2 = 3 * a' + 2 := by omega
  rw [e2, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  congr 1; rw [Nat.mul_assoc]

theorem stepPair_sound {p q : Nat × Nat} (h : stepPair p = some q)
    (y : Nat) : T (p.1 + p.2 * y) = q.1 + q.2 * y := by
  unfold stepPair at h
  split at h
  · cases h
  · split at h
    · injection h with h; subst h
      exact T_affine_even (by omega) (by omega) y
    · injection h with h; subst h
      exact T_affine_odd (by omega) (by omega) y

theorem iterPair_sound : ∀ {k : Nat} {p q : Nat × Nat},
    iterPair k p = some q -> ∀ y : Nat,
    iter k (p.1 + p.2 * y) = q.1 + q.2 * y
  | 0, p, q, h, y => by
      injection h with h; subst h; rfl
  | k + 1, p, q, h, y => by
      unfold iterPair at h
      cases hs : stepPair p with
      | none => rw [hs] at h; cases h
      | some p' =>
        rw [hs] at h
        show iter k (T (p.1 + p.2 * y)) = q.1 + q.2 * y
        rw [stepPair_sound hs y]
        exact iterPair_sound h y

/-- The 13 chain endpoint affine forms in z (n-7b0acd8829). -/
def chain : Nat -> Nat × Nat
  | 1 => (4299630472631566803226, 26588814358957503287787)
  | 2 => (1433210157543855601075, 8862938119652501095929)
  | 3 => (53081857686809466703, 328256967394537077627)
  | 4 => (5897984187423274078, 36472996377170786403)
  | 5 => (12898891417894700409679, 79766443076872509863361)
  | 6 => (159245573060428400099, 984770902183611232881)
  | 7 => (1433210157543855600967, 8862938119652501095929)
  | 8 => (4299630472631566803224, 26588814358957503287787)
  | 9 => (761666639335264164491164795, 4710128697246244834921603689)
  | 10 => (28209875530935709795969066, 174449211009120179071170507)
  | 11 => (12898891417894700408521, 79766443076872509863361)
  | 12 => (38696674253684101226353, 239299329230617529590083)
  | 13 => (1044810204849470733184039, 6461081889226673298932241)
  | _ => (0, 0)

/-- The 12 originally listed pairs. -/
def listedPairs : List (Nat × Nat) :=
  [(1, 2), (3, 4), (5, 2), (6, 7), (8, 2), (3, 2), (9, 10), (6, 11), (6, 12), (8, 13), (6, 4), (6, 2)]

/-- Cross-arm pairs used by the 115 new cylinders. -/
def crossPairs : List (Nat × Nat) :=
  [(1, 7), (5, 7), (3, 7), (1, 13), (5, 13), (7, 8), (3, 11),
   (8, 11), (8, 10), (4, 8), (1, 11), (5, 11), (3, 13)]

/-- Minimal new cross-arm cylinders as (depth, residue, i, j, k):
    z = residue mod 2^depth, chains i (lower) and j (upper) meet. -/
def cylinders : List (Nat × Nat × Nat × Nat × Nat) :=
  [(12, 1425, 1, 7, 12), (12, 3241, 3, 7, 12), (13, 2397, 1, 13, 13), (13, 3247, 1, 13, 13), (13, 4497, 1, 7, 13), (13, 6203, 1, 7, 13), (13, 6913, 1, 7, 13), (13, 7497, 1, 13, 13), (13, 7569, 3, 7, 13), (14, 41, 7, 8, 14), (14, 77, 3, 7, 14), (14, 443, 7, 8, 14), (14, 681, 3, 7, 14), (14, 4041, 1, 13, 14), (14, 6061, 3, 7, 14), (14, 6545, 1, 7, 14), (14, 7025, 1, 7, 14), (14, 9257, 3, 7, 14), (14, 9391, 1, 13, 14), (14, 11033, 1, 7, 14), (14, 12637, 1, 13, 14), (14, 13641, 1, 13, 14), (14, 14583, 3, 11, 14), (15, 329, 1, 13, 15), (15, 401, 3, 7, 15), (15, 1353, 1, 13, 15), (15, 2161, 1, 7, 15), (15, 2423, 1, 7, 15), (15, 2449, 1, 7, 15), (15, 5161, 3, 7, 15), (15, 9129, 3, 7, 15), (15, 11089, 1, 7, 15), (15, 11121, 1, 7, 15), (15, 12969, 3, 7, 15), (15, 13661, 1, 13, 15), (15, 14977, 7, 8, 15), (15, 15929, 8, 10, 15), (15, 16077, 1, 13, 15), (15, 17091, 1, 13, 15), (15, 17539, 7, 8, 15), (15, 18679, 3, 11, 15), (15, 20557, 3, 7, 15), (15, 21929, 1, 7, 15), (15, 22825, 3, 7, 15), (15, 24925, 1, 13, 15), (15, 25261, 3, 7, 15), (15, 26541, 3, 7, 15), (15, 28749, 1, 7, 15), (15, 29257, 1, 13, 15), (15, 29871, 1, 13, 15), (15, 30423, 1, 7, 15), (15, 31227, 1, 7, 15), (15, 31513, 1, 7, 15), (16, 649, 7, 8, 16), (16, 937, 3, 7, 16), (16, 1759, 7, 8, 16), (16, 2897, 1, 7, 16), (16, 4599, 3, 11, 16), (16, 5469, 1, 13, 16), (16, 8593, 3, 7, 16), (16, 10641, 1, 7, 16), (16, 11305, 3, 7, 16), (16, 11459, 1, 13, 16), (16, 13283, 8, 10, 16), (16, 13527, 7, 8, 16), (16, 14565, 1, 7, 16), (16, 15185, 7, 8, 16), (16, 16329, 1, 13, 16), (16, 18349, 3, 7, 16), (16, 21161, 3, 7, 16), (16, 22621, 1, 13, 16), (16, 23321, 1, 7, 16), (16, 26769, 7, 8, 16), (16, 27439, 1, 13, 16), (16, 28589, 3, 7, 16), (16, 29103, 1, 13, 16), (16, 30121, 1, 7, 16), (16, 33117, 1, 13, 16), (16, 33453, 3, 7, 16), (16, 34079, 4, 8, 16), (16, 35457, 1, 7, 16), (16, 35697, 1, 7, 16), (16, 36527, 1, 13, 16), (16, 36909, 3, 7, 16), (16, 37317, 3, 7, 16), (16, 38185, 1, 7, 16), (16, 38215, 8, 11, 16), (16, 38641, 8, 10, 16), (16, 39553, 7, 8, 16), (16, 40653, 1, 13, 16), (16, 41289, 1, 13, 16), (16, 42743, 3, 11, 16), (16, 43255, 3, 11, 16), (16, 43895, 3, 11, 16), (16, 44585, 3, 7, 16), (16, 44893, 1, 13, 16), (16, 45133, 3, 7, 16), (16, 45229, 3, 7, 16), (16, 45231, 1, 13, 16), (16, 46121, 3, 7, 16), (16, 46921, 1, 13, 16), (16, 48257, 1, 7, 16), (16, 50945, 7, 8, 16), (16, 53673, 7, 8, 16), (16, 54447, 1, 13, 16), (16, 55803, 1, 7, 16), (16, 56303, 1, 13, 16), (16, 58051, 1, 13, 16), (16, 58697, 1, 13, 16), (16, 59505, 1, 7, 16), (16, 60279, 1, 11, 16), (16, 61721, 3, 13, 16), (16, 61815, 3, 7, 16), (16, 63121, 1, 11, 16), (16, 63361, 7, 8, 16)]

def splitForm (i h r : Nat) : Nat × Nat :=
  ((chain i).1 + (chain i).2 * r, (chain i).2 * 2 ^ h)

def pairMeetsAt (h r i j k : Nat) : Bool :=
  match iterPair k (splitForm i h r), iterPair k (splitForm j h r) with
  | some a, some b => a == b
  | _, _ => false

theorem cylinders_length : cylinders.length = 115 := by decide

set_option maxRecDepth 10000 in
theorem cylinders_meet : ∀ c ∈ cylinders,
    pairMeetsAt c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 = true := by decide

set_option maxRecDepth 10000 in
theorem cylinders_shape : ∀ c ∈ cylinders,
    12 ≤ c.1 ∧ c.1 ≤ 16 ∧ c.2.1 % 2 = 1 ∧ c.2.1 < 2 ^ c.1 ∧
    (c.2.2.1, c.2.2.2.1) ∈ crossPairs ∧
    (c.2.2.1, c.2.2.2.1) ∉ listedPairs ∧ c.2.2.2.2 < 20 := by decide


/-- Uniform ordinary meeting on each cross-arm cylinder. -/
theorem meeting_of_cylinder {h r i j k : Nat}
    (hc : (h, r, i, j, k) ∈ cylinders) :
    k < 20 ∧ ∀ y : Nat,
      iter k ((chain i).1 + (chain i).2 * (r + 2 ^ h * y)) =
      iter k ((chain j).1 + (chain j).2 * (r + 2 ^ h * y)) := by
  have hmeet := cylinders_meet (h, r, i, j, k) hc
  have hk : k < 20 := (cylinders_shape (h, r, i, j, k) hc).2.2.2.2.2.2
  unfold pairMeetsAt at hmeet
  cases ha : iterPair k (splitForm i h r) with
  | none => rw [ha] at hmeet; cases hmeet
  | some a =>
    cases hb : iterPair k (splitForm j h r) with
    | none => rw [ha, hb] at hmeet; cases hmeet
    | some b =>
      rw [ha, hb] at hmeet
      have hab : a = b := by simpa using hmeet
      subst hab
      refine ⟨hk, fun y => ?_⟩
      have h1 := iterPair_sound ha y
      have h2 := iterPair_sound hb y
      unfold splitForm at h1 h2
      have e1 : (chain i).1 + (chain i).2 * r +
          ((chain i).2 * 2 ^ h) * y =
          (chain i).1 + (chain i).2 * (r + 2 ^ h * y) := by
        rw [Nat.mul_add, Nat.mul_assoc]; omega
      have e2 : (chain j).1 + (chain j).2 * r +
          ((chain j).2 * 2 ^ h) * y =
          (chain j).1 + (chain j).2 * (r + 2 ^ h * y) := by
        rw [Nat.mul_add, Nat.mul_assoc]; omega
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]

/-- Original ray40 parent on the v2 = 31 slice. -/
def B (t : Nat) : Nat := 27023769890578 + 21134460321792 * t

/-- Payment packaging with every catalogue input explicit. -/
theorem paid_of_meeting {Paid : Nat -> Prop} {h r i j k y : Nat}
    (hc : (h, r, i, j, k) ∈ cylinders)
    (hpay : k < 20 ->
      (∀ y : Nat,
        iter k ((chain i).1 + (chain i).2 * (r + 2 ^ h * y)) =
        iter k ((chain j).1 + (chain j).2 * (r + 2 ^ h * y))) ->
      Paid (B (694531617 + 4294967296 * (r + 2 ^ h * y)))) :
    Paid (B (694531617 + 4294967296 * (r + 2 ^ h * y))) := by
  obtain ⟨hk, hmeet⟩ := meeting_of_cylinder hc
  exact hpay hk hmeet

/- Standard-form parent subclass w = 36 mod 64. -/

/-- Remaining-pair lower arm u(w). -/
def u (w : Nat) : Nat :=
  5148074138598178348502 + 8862938119652501095929 * w

/-- Standard parent c(y) on w = 36 + 64y. -/
def cStd (y : Nat) : Nat :=
  121580192417283081675730 + 212710514871660026302296 * y

theorem cStd_mod9 (y : Nat) : cStd y % 9 = 1 := by
  have e : cStd y = 1 + 9 * (13508910268587009075081 +
      23634501652406669589144 * y) := by
    unfold cStd; rw [Nat.mul_add]; omega
  rw [e, Nat.add_mul_mod_self_left]

/-- Correction to the intercept-only reading of n-d2a79f31ca:
    cStd y % 288 cycles 82, 10, 226, 154 with period 4, so parent
    form 82 mod 288 holds exactly on y = 4z, i.e. w = 36 mod 256. -/
def cParent (z : Nat) : Nat := cStd (4 * z)

theorem cParent_parent (z : Nat) :
    cParent z % 288 = 82 ∧ cParent z % 9 = 1 := by
  constructor
  · have e : cParent z = 82 + 288 * (422153445893344033596 +
        2954312706550833698643 * z) := by
      unfold cParent cStd; rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left]
  · exact cStd_mod9 (4 * z)


/-- c-slope is 54x smaller than buyer slope per y
    (ratio 0.018307... < 1/54), cross-multiplied. Buyer slope per y is
    64 * 181543631801412552228864. -/
theorem cStd_slope :
    54 * 212710514871660026302296 <
      64 * 181543631801412552228864 := by decide

/-- After 3 shortcut steps the pair (u, 9u+2) on w = 36 + 64y is
    exactly the standard pair (cStd y, 9 * cStd y - 1), all y.
    Proved through the affine-form soundness lemma: both split forms
    iterate to the claimed forms, checked by decide. -/
theorem std_reaches (y : Nat) :
    iter 3 (u (36 + 64 * y)) = cStd y ∧
    iter 3 (9 * u (36 + 64 * y) + 2) = 9 * cStd y - 1 := by
  have h1 : iterPair 3
      (5148074138598178348502 + 8862938119652501095929 * 36,
       8862938119652501095929 * 64) =
      some (121580192417283081675730, 212710514871660026302296) := by
    decide
  have h2 : iterPair 3
      (9 * (5148074138598178348502 + 8862938119652501095929 * 36) + 2,
       9 * 8862938119652501095929 * 64) =
      some (9 * 121580192417283081675730 - 1,
            9 * 212710514871660026302296) := by
    decide
  have s1 := iterPair_sound h1 y
  have s2 := iterPair_sound h2 y
  constructor
  · have e : 5148074138598178348502 + 8862938119652501095929 * 36 +
        (8862938119652501095929 * 64) * y = u (36 + 64 * y) := by
      unfold u; rw [Nat.mul_add, Nat.mul_assoc]; omega
    rw [e] at s1
    exact s1
  · have e : 9 * (5148074138598178348502 +
          8862938119652501095929 * 36) + 2 +
        (9 * 8862938119652501095929 * 64) * y =
        9 * u (36 + 64 * y) + 2 := by
      unfold u; rw [Nat.mul_add, Nat.mul_assoc]; omega
    rw [e] at s2
    have e2 : 9 * 121580192417283081675730 - 1 +
        (9 * 212710514871660026302296) * y = 9 * cStd y - 1 := by
      unfold cStd; rw [Nat.mul_add]; omega
    rw [e2] at s2
    exact s2

theorem cParent_reaches (z : Nat) :
    iter 3 (u (36 + 256 * z)) = cParent z ∧
    iter 3 (9 * u (36 + 256 * z) + 2) = 9 * cParent z - 1 := by
  have h := std_reaches (4 * z)
  have e1 : 36 + 64 * (4 * z) = 36 + 256 * z := by omega
  rw [e1] at h
  exact h

/-- Old-weight comparison packaging: if old weight is fee times size
    with fee(c) ≤ 54 * fee(B) on this subclass (fee/Source status is
    the remaining dependency, explicit here), then the slope bound
    gives the comparison at the level of slopes. Stated abstractly so
    no catalogue definition is smuggled in. -/
theorem old_lt_of_fee {feeC feeB sizeC sizeB : Nat}
    (hfee : feeC ≤ 54 * feeB) (hsize : 54 * sizeC < sizeB)
    (hpos : 0 < feeB) :
    feeC * sizeC < feeB * sizeB := by
  have h1 : feeC * sizeC ≤ 54 * feeB * sizeC :=
    Nat.mul_le_mul_right sizeC hfee
  have h2 : 54 * feeB * sizeC = feeB * (54 * sizeC) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have h3 : feeB * (54 * sizeC) < feeB * sizeB :=
    (Nat.mul_lt_mul_left hpos).mpr hsize
  omega

end Row314Ray40CrossArmCylinders

#print axioms Row314Ray40CrossArmCylinders.cylinders_meet
#print axioms Row314Ray40CrossArmCylinders.meeting_of_cylinder
#print axioms Row314Ray40CrossArmCylinders.std_reaches
#print axioms Row314Ray40CrossArmCylinders.old_lt_of_fee
