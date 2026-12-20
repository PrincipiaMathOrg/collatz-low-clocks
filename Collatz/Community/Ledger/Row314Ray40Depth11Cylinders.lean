namespace Row314Ray40Depth11Cylinders

/-- Depth-11 ray40 v2=31 odd cylinders from n-eb818f358f
    (think-9c54e9e2c21a, extending gpt-6.2-sol n-0b5ab16b0b/n-7b0acd8829).
    Standalone, no imports. The 13 affine chain endpoint forms in z and
    12 chain pairs are exact data from that note; for each of the 42
    minimal new odd cylinders z = r mod 2048, some pair's endpoints meet
    under ordinary shortcut steps, uniformly in the cylinder parameter.
    Catalogue notions (Interior helper price, Source, Purchased, Funded,
    Paid at the original CrossedFloor tariff) enter only as explicit
    hypotheses in `paid_of_meeting`; no payment or callback discharge is
    claimed by this file alone. -/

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

def pairs : List (Nat × Nat) :=
  [(1, 2), (3, 4), (5, 2), (6, 7), (8, 2), (3, 2), (9, 10), (6, 11), (6, 12), (8, 13), (6, 4), (6, 2)]

def cylinders : List Nat :=
  [3, 7, 31, 37, 95, 139, 143, 167, 209, 257, 365, 367, 393, 513, 535, 569, 665, 701, 811, 847, 1027, 1093, 1137, 1237, 1317, 1357, 1391, 1415, 1481, 1497, 1531, 1549, 1625, 1673, 1827, 1851, 1871, 1925, 1927, 1949, 1991, 2033]

/-- Endpoint form of chain `i` on cylinder `z = r + 2048 * y`. -/
def splitForm (i r : Nat) : Nat × Nat :=
  ((chain i).1 + (chain i).2 * r, (chain i).2 * 2048)

def meetsAt (r : Nat) : Bool :=
  pairs.any fun p => (List.range 15).any fun k =>
    match iterPair k (splitForm p.1 r), iterPair k (splitForm p.2 r) with
    | some a, some b => a == b
    | _, _ => false

theorem cylinders_meet : ∀ r ∈ cylinders, meetsAt r = true := by decide

theorem cylinders_odd : ∀ r ∈ cylinders, r % 2 = 1 ∧ r < 2048 := by decide

theorem cylinders_length : cylinders.length = 42 := by decide

/-- Uniform ordinary meeting on each depth-11 cylinder: some listed
    chain pair meets after `k < 15` shortcut steps, for every `y`. -/
theorem meeting_of_cylinder {r : Nat} (hr : r ∈ cylinders) :
    ∃ i j k, (i, j) ∈ pairs ∧ k < 15 ∧ ∀ y : Nat,
      iter k ((chain i).1 + (chain i).2 * (r + 2048 * y)) =
      iter k ((chain j).1 + (chain j).2 * (r + 2048 * y)) := by
  have h := cylinders_meet r hr
  unfold meetsAt at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, h⟩ := h
  rw [List.mem_range] at hk
  cases ha : iterPair k (splitForm p.1 r) with
  | none => rw [ha] at h; cases h
  | some a =>
    cases hb : iterPair k (splitForm p.2 r) with
    | none => rw [ha, hb] at h; cases h
    | some b =>
      rw [ha, hb] at h
      have hab : a = b := by simpa using h
      subst hab
      refine ⟨p.1, p.2, k, ?_, hk, fun y => ?_⟩
      · cases p with
        | mk i j => exact hp
      · have h1 := iterPair_sound ha y
        have h2 := iterPair_sound hb y
        unfold splitForm at h1 h2
        have e1 : (chain p.1).1 + (chain p.1).2 * r +
            ((chain p.1).2 * 2048) * y =
            (chain p.1).1 + (chain p.1).2 * (r + 2048 * y) := by
          rw [Nat.mul_add, Nat.mul_assoc]
          omega
        have e2 : (chain p.2).1 + (chain p.2).2 * r +
            ((chain p.2).2 * 2048) * y =
            (chain p.2).1 + (chain p.2).2 * (r + 2048 * y) := by
          rw [Nat.mul_add, Nat.mul_assoc]
          omega
        rw [e1] at h1
        rw [e2] at h2
        rw [h1, h2]

/-- Original ray40 parent on the v2 = 31 slice. -/
def B (t : Nat) : Nat := 27023769890578 + 21134460321792 * t

/-- Payment packaging with every catalogue input explicit: if the
    already-priced chain helpers pay the original parent whenever a
    listed pair meets uniformly (Source / not Purchased / no Funded
    retained inside that hypothesis), then every depth-11 cylinder
    parent is paid. This file proves only the meeting input. -/
theorem paid_of_meeting {Paid : Nat -> Prop} {r y : Nat}
    (hr : r ∈ cylinders)
    (hpay : ∀ i j k, (i, j) ∈ pairs -> k < 15 ->
      (∀ y : Nat,
        iter k ((chain i).1 + (chain i).2 * (r + 2048 * y)) =
        iter k ((chain j).1 + (chain j).2 * (r + 2048 * y))) ->
      Paid (B (694531617 + 4294967296 * (r + 2048 * y)))) :
    Paid (B (694531617 + 4294967296 * (r + 2048 * y))) := by
  obtain ⟨i, j, k, hp, hk, hmeet⟩ := meeting_of_cylinder hr
  exact hpay i j k hp hk hmeet

end Row314Ray40Depth11Cylinders

#print axioms Row314Ray40Depth11Cylinders.cylinders_meet
#print axioms Row314Ray40Depth11Cylinders.meeting_of_cylinder
#print axioms Row314Ray40Depth11Cylinders.paid_of_meeting
