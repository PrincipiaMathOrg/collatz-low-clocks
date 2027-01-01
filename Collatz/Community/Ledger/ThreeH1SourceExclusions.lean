/- Three concrete H1 terminal/Shield exclusions: arithmetic core
   (part lean-474c8d45d66b, triage classification n-0b16f3c3b0,
   source kelvinleung n-e6e5fcf5b7).

   Standalone, no imports.  Verification/formalization of
   kelvinleung's three progressions, not a new mechanism.  For each
   class this proves uniformly in n: the parent form c = 82+288h
   with h even, the selected owner's ordinary arm contact
   T^j O = T^j (9O-1), the Foot gate congruence
   O = base (mod gate slope), and that each of the two raw Shield
   gate intersections lies on the c progression on its stated
   subprogression.  The consumer `no_source_of_interfaces` then
   excludes a Source-shaped disjunction given three explicit
   inputs not reproved here: catalogue exhaustiveness (Shield
   implies one of the two gate hits), CarrySix failure at both
   hits, and the all-tariff Discounted exclusion.  Selector
   incidence / primitive membership and the identification with
   Row314ResidualBuyerRank.Source at actual rank also remain
   explicit.  No callback is discharged; Collatz is not proved. -/

namespace ThreeH1SourceExclusions

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

/-- One shortcut step on a value plus an even transported term:
    the term halves, with an extra factor 3 exactly when the
    unshifted value is odd. -/
theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport: a high part `2^N * u` is carried
    through `k <= N` shortcut steps, multiplied by `3` once per
    odd term and halved once per step. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      -- transported term at step k is twice the step-(k+1) unit
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]


/-- Synchronized owner contact: if the arms meet at the base with
    slope ratio 9, they meet on the whole progression whose slope
    is `2^j * k`. -/
theorem sync (a k j : Nat) (ha : 0 < a)
    (base : iter j a = iter j (9 * a - 1))
    (speed : 3 ^ oddCount j a = 9 * 3 ^ oddCount j (9 * a - 1))
    (n : Nat) :
    iter j (a + 2 ^ j * k * n)
      = iter j (9 * (a + 2 ^ j * k * n) - 1) := by
  have e1 : a + 2 ^ j * k * n = a + 2 ^ j * (k * n) := by
    rw [Nat.mul_assoc]
  have e2 : 9 * (a + 2 ^ j * (k * n)) - 1
      = (9 * a - 1) + 2 ^ j * (9 * (k * n)) := by
    have h : 9 * (a + 2 ^ j * (k * n))
        = 9 * a + 2 ^ j * (9 * (k * n)) := by
      rw [Nat.mul_add]
      congr 1
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  rw [e1, e2, transport j j a (k * n) (Nat.le_refl j),
    transport j j (9 * a - 1) (9 * (k * n)) (Nat.le_refl j)]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  rw [base]
  congr 1
  rw [speed]
  simp [Nat.mul_assoc, Nat.mul_comm]


/-- class1: parent form with even h. -/
theorem class1_parent (n : Nat) :
    ∃ h, 165473938 + 115964116992 * n = 82 + 288 * h ∧ h % 2 = 0 :=
  ⟨574562 + 402653184 * n, by omega, by omega⟩

/-- class1: selected owner arms merge at clock 28, uniformly. -/
theorem class1_contact (n : Nat) :
    iter 28 (93079090 + 65229815808 * n)
      = iter 28 (9 * (93079090 + 65229815808 * n) - 1) := by
  have e : 93079090 + 65229815808 * n = 93079090 + 2 ^ 28 * 243 * n := by
    have h : 65229815808 = 2 ^ 28 * 243 := by decide
    rw [h]
  rw [e]
  exact sync 93079090 243 28 (by decide) (by decide +kernel)
    (by decide +kernel) n

/-- class1: Foot gate congruence, uniformly. -/
theorem class1_foot_congruence (n : Nat) :
    (93079090 + 65229815808 * n) % 63700992 = 29378098 := by
  have e : 65229815808 * n = 63700992 * (1024 * n) := by
    have h : 65229815808 = 63700992 * 1024 := by decide
    rw [h, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]

/-- class1: raw Shield gate hit 1 lies on the progression
    exactly on its stated subprogression. -/
theorem class1_shield_hit1 (v : Nat) :
    15176431954 + 8264970432 * (57280135 + 67108864 * v)
      = 165473938 + 115964116992 * (4082458 + 4782969 * v) := by
  have h1 : 15176431954 + 8264970432 * 57280135 = 165473938 + 115964116992 * 4082458 := by decide
  have h2 : 8264970432 * 67108864 = 115964116992 * 4782969 := by decide
  have e1 : 15176431954 + 8264970432 * (57280135 + 67108864 * v)
      = (15176431954 + 8264970432 * 57280135) + (8264970432 * 67108864) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have e2 : 165473938 + 115964116992 * (4082458 + 4782969 * v)
      = (165473938 + 115964116992 * 4082458) + (115964116992 * 4782969) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  rw [e1, e2, h1, h2]

/-- class1: raw Shield gate hit 2 lies on the progression
    exactly on its stated subprogression. -/
theorem class1_shield_hit2 (v : Nat) :
    492454744210 + 297538935552 * (14911226 + 16777216 * v)
      = 165473938 + 115964116992 * (38258997 + 43046721 * v) := by
  have h1 : 492454744210 + 297538935552 * 14911226 = 165473938 + 115964116992 * 38258997 := by decide
  have h2 : 297538935552 * 16777216 = 115964116992 * 43046721 := by decide
  have e1 : 492454744210 + 297538935552 * (14911226 + 16777216 * v)
      = (492454744210 + 297538935552 * 14911226) + (297538935552 * 16777216) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have e2 : 165473938 + 115964116992 * (38258997 + 43046721 * v)
      = (165473938 + 115964116992 * 38258997) + (115964116992 * 43046721) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  rw [e1, e2, h1, h2]

/-- class2: parent form with even h. -/
theorem class2_parent (n : Nat) :
    ∃ h, 44080786 + 22265110462464 * n = 82 + 288 * h ∧ h % 2 = 0 :=
  ⟨153058 + 77309411328 * n, by omega, by omega⟩

/-- class2: selected owner arms merge at clock 34, uniformly. -/
theorem class2_contact (n : Nat) :
    iter 34 (24795442 + 12524124635136 * n)
      = iter 34 (9 * (24795442 + 12524124635136 * n) - 1) := by
  have e : 24795442 + 12524124635136 * n = 24795442 + 2 ^ 34 * 729 * n := by
    have h : 12524124635136 = 2 ^ 34 * 729 := by decide
    rw [h]
  rw [e]
  exact sync 24795442 729 34 (by decide) (by decide +kernel)
    (by decide +kernel) n

/-- class2: Foot gate congruence, uniformly. -/
theorem class2_foot_congruence (n : Nat) :
    (24795442 + 12524124635136 * n) % 37748736 = 24795442 := by
  have e : 12524124635136 * n = 37748736 * (331776 * n) := by
    have h : 12524124635136 = 37748736 * 331776 := by decide
    rw [h, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]

/-- class2: raw Shield gate hit 1 lies on the progression
    exactly on its stated subprogression. -/
theorem class2_shield_hit1 (v : Nat) :
    21625767442 + 16529940864 * (678600699 + 2147483648 * v)
      = 44080786 + 22265110462464 * (503803 + 1594323 * v) := by
  have h1 : 21625767442 + 16529940864 * 678600699 = 44080786 + 22265110462464 * 503803 := by decide
  have h2 : 16529940864 * 2147483648 = 22265110462464 * 1594323 := by decide
  have e1 : 21625767442 + 16529940864 * (678600699 + 2147483648 * v)
      = (21625767442 + 16529940864 * 678600699) + (16529940864 * 2147483648) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have e2 : 44080786 + 22265110462464 * (503803 + 1594323 * v)
      = (44080786 + 22265110462464 * 503803) + (22265110462464 * 1594323) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  rw [e1, e2, h1, h2]

/-- class2: raw Shield gate hit 2 lies on the progression
    exactly on its stated subprogression. -/
theorem class2_shield_hit2 (v : Nat) :
    6230707858 + 5509980288 * (1396496160 + 2147483648 * v)
      = 44080786 + 22265110462464 * (345593 + 531441 * v) := by
  have h1 : 6230707858 + 5509980288 * 1396496160 = 44080786 + 22265110462464 * 345593 := by decide
  have h2 : 5509980288 * 2147483648 = 22265110462464 * 531441 := by decide
  have e1 : 6230707858 + 5509980288 * (1396496160 + 2147483648 * v)
      = (6230707858 + 5509980288 * 1396496160) + (5509980288 * 2147483648) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have e2 : 44080786 + 22265110462464 * (345593 + 531441 * v)
      = (44080786 + 22265110462464 * 345593) + (22265110462464 * 531441) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  rw [e1, e2, h1, h2]

/-- class3: parent form with even h. -/
theorem class3_parent (n : Nat) :
    ∃ h, 139042450 + 22265110462464 * n = 82 + 288 * h ∧ h % 2 = 0 :=
  ⟨482786 + 77309411328 * n, by omega, by omega⟩

/-- class3: selected owner arms merge at clock 34, uniformly. -/
theorem class3_contact (n : Nat) :
    iter 34 (78211378 + 12524124635136 * n)
      = iter 34 (9 * (78211378 + 12524124635136 * n) - 1) := by
  have e : 78211378 + 12524124635136 * n = 78211378 + 2 ^ 34 * 729 * n := by
    have h : 12524124635136 = 2 ^ 34 * 729 := by decide
    rw [h]
  rw [e]
  exact sync 78211378 729 34 (by decide) (by decide +kernel)
    (by decide +kernel) n

/-- class3: Foot gate congruence, uniformly. -/
theorem class3_foot_congruence (n : Nat) :
    (78211378 + 12524124635136 * n) % 75497472 = 2713906 := by
  have e : 12524124635136 * n = 75497472 * (165888 * n) := by
    have h : 12524124635136 = 75497472 * 165888 := by decide
    rw [h, Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]

/-- class3: raw Shield gate hit 1 lies on the progression
    exactly on its stated subprogression. -/
theorem class3_shield_hit1 (v : Nat) :
    14031830674 + 13060694016 * (29560221 + 33554432 * v)
      = 139042450 + 22265110462464 * (17340 + 19683 * v) := by
  have h1 : 14031830674 + 13060694016 * 29560221 = 139042450 + 22265110462464 * 17340 := by decide
  have h2 : 13060694016 * 33554432 = 22265110462464 * 19683 := by decide
  have e1 : 14031830674 + 13060694016 * (29560221 + 33554432 * v)
      = (14031830674 + 13060694016 * 29560221) + (13060694016 * 33554432) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have e2 : 139042450 + 22265110462464 * (17340 + 19683 * v)
      = (139042450 + 22265110462464 * 17340) + (22265110462464 * 19683) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  rw [e1, e2, h1, h2]

/-- class3: raw Shield gate hit 2 lies on the progression
    exactly on its stated subprogression. -/
theorem class3_shield_hit2 (v : Nat) :
    15176431954 + 8264970432 * (3608321223 + 4294967296 * v)
      = 139042450 + 22265110462464 * (1339435 + 1594323 * v) := by
  have h1 : 15176431954 + 8264970432 * 3608321223 = 139042450 + 22265110462464 * 1339435 := by decide
  have h2 : 8264970432 * 4294967296 = 22265110462464 * 1594323 := by decide
  have e1 : 15176431954 + 8264970432 * (3608321223 + 4294967296 * v)
      = (15176431954 + 8264970432 * 3608321223) + (8264970432 * 4294967296) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have e2 : 139042450 + 22265110462464 * (1339435 + 1594323 * v)
      = (139042450 + 22265110462464 * 1339435) + (22265110462464 * 1594323) * v := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  rw [e1, e2, h1, h2]

/-- Abstract no-Source consumer.  `Shield`/`Discounted` are the
    actual predicates at the unchanged original rank, supplied by
    the caller; catalogue exhaustiveness, CarrySix failure at the
    two gate hits, and the all-tariff Discounted exclusion are
    explicit hypotheses. -/
theorem no_source_of_interfaces
    (Shield Discounted : Nat → Prop) (c : Nat)
    (hcat : Shield c → False)
    (hdisc : ¬ Discounted c) :
    ¬ (Shield c ∨ Discounted c) := by
  rintro (h | h)
  · exact hcat h
  · exact hdisc h

/-- Two-hit form: Shield implies one of two gate hits, and each
    hit is CarrySix-ineligible, hence no Shield. -/
theorem no_shield_of_two_hits
    (Shield Hit1 Hit2 : Nat → Prop) (c : Nat)
    (hcat : Shield c → Hit1 c ∨ Hit2 c)
    (h1 : ¬ Hit1 c) (h2 : ¬ Hit2 c) :
    ¬ Shield c := by
  intro h
  rcases hcat h with h | h
  · exact h1 h
  · exact h2 h

#print axioms class1_contact
#print axioms class2_contact
#print axioms class3_contact
#print axioms class1_foot_congruence
#print axioms no_source_of_interfaces

end ThreeH1SourceExclusions
