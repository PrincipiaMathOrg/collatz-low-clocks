import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # The exact (2;3,6) parent progression and the m9/m10 gate-mask delta

Row (2;3,6), lane B of the clock-two comparison list charges one extra residue class:
`m9` is `m10` with the class `(576,136)` replaced by `(288,136)`, and `136 mod 288` is the union
of `136 mod 576` and `424 mod 576`.

* `parent_progression`: `B % 576 = 424` is exactly the admitted-parent progression
  `B = 8*u`, `B % 9 = 1`, `u` odd, `v` odd, `3^6*u = 1+4*v`, with the witnesses
  `u = 53+72*k`, `v = 9659+13122*k` at `B = 424+576*k` (`parent_progression_witness`).
* `permit_nine_iff_ten`: a gate form `(x,y)` is permitted by `m9` iff it is permitted by `m10`
  and its values avoid `424 mod 576`, i.e. `x % gcd y 576 ≠ 424 % gcd y 576`. The nine common
  classes cancel; the delta is the congruence identity between `gcd y 288` and `gcd y 576`.
* `free_nine_iff`, `rank_nine_charged`, `rank_nine_eq_ten`: the same delta at the level of
  numbers and of the rank, whose charged mark is `152*n`.

Part lean-51746dd9f703. -/

namespace CollatzConjecture.TriplingTwoThreeSixMaskDelta

/-- The ten charged classes of row (2;3,6) lane B with `136 mod 288` split at `576`. -/
def maskTen : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(576,136),(576,172),(576,280)]

/-- `m9`: `m10` with `(576,136)` replaced by `(288,136)`. -/
def maskNine : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]

/-! ## (1) The exact parent progression of `424 mod 576` -/

/-- The witnesses: at `B = 424+576*k` the parent data is `u = 53+72*k`, `v = 9659+13122*k`. -/
theorem parent_progression_witness (k : ℕ) :
    424+576*k = 8*(53+72*k) ∧ (424+576*k) % 9 = 1 ∧ Odd (53+72*k) ∧ Odd (9659+13122*k) ∧
      3^6*(53+72*k) = 1+4*(9659+13122*k) :=
  ⟨by ring, by omega, ⟨26+36*k, by ring⟩, ⟨4829+6561*k, by ring⟩, by ring⟩

/-- `B % 576 = 424` is exactly the (2;3,6) parent progression. -/
theorem parent_progression (B : ℕ) :
    B % 576 = 424 ↔ ∃ u v : ℕ, B = 8*u ∧ B % 9 = 1 ∧ Odd u ∧ Odd v ∧ 3^6*u = 1+4*v := by
  constructor
  · intro h
    exact ⟨53+72*(B/576), 9659+13122*(B/576), by omega, by omega,
      ⟨26+36*(B/576), by ring⟩, ⟨4829+6561*(B/576), by ring⟩, by ring⟩
  · rintro ⟨u, v, hB, h9, -, ⟨w, rfl⟩, heq⟩
    rw [show (3:ℕ)^6 = 729 from by norm_num] at heq
    omega

/-! ## (2) The gate-mask delta -/

/-- The two lifts modulo 576 of `136` modulo `288`. -/
theorem lift_136 (n : ℕ) : n % 288 = 136 ↔ (n % 576 = 136 ∨ n % 576 = 424) := by omega

private theorem mod_eq_iff_dvd (n a b : ℕ) : (a % n = b % n) ↔ ((n:ℤ) ∣ (b:ℤ) - (a:ℤ)) :=
  Nat.modEq_iff_dvd

/-- A divisor `d` of 576 and `e = gcd d 288`: an integer is divisible by `e` exactly when it is
divisible by `d` after a shift by `0` or `288`. Only `d ∣ 576` is used, through `288*2 = 576`. -/
private theorem gcd_dvd_split {d : ℕ} (hd : d ∣ 576) (z : ℤ) :
    ((Nat.gcd d 288 : ℤ) ∣ z) ↔ ((d:ℤ) ∣ z ∨ (d:ℤ) ∣ z + 288) := by
  have hz576 : (d:ℤ) ∣ 576 := by exact_mod_cast Int.natCast_dvd_natCast.mpr hd
  have hleft : ((Nat.gcd d 288 : ℕ) : ℤ) ∣ (d:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d 288)
  have hright : ((Nat.gcd d 288 : ℕ) : ℤ) ∣ (288:ℤ) := by
    exact_mod_cast Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d 288)
  constructor
  · rintro ⟨w, hw⟩
    have bez : ((Nat.gcd d 288 : ℕ) : ℤ) = (d:ℤ) * Nat.gcdA d 288 + (288:ℕ) * Nat.gcdB d 288 :=
      Nat.gcd_eq_gcd_ab d 288
    have hzz : z = (d:ℤ) * (Nat.gcdA d 288 * w) + 288 * (Nat.gcdB d 288 * w) := by
      rw [hw, bez]; push_cast; ring
    rcases Int.emod_two_eq_zero_or_one (Nat.gcdB d 288 * w) with hp | hp
    · left
      obtain ⟨q, hq⟩ : ∃ q : ℤ, Nat.gcdB d 288 * w = 2 * q :=
        ⟨(Nat.gcdB d 288 * w) / 2, by omega⟩
      have hz : z = (d:ℤ) * (Nat.gcdA d 288 * w) + 576 * q := by rw [hzz, hq]; ring
      rw [hz]
      exact dvd_add (dvd_mul_right _ _) (hz576.mul_right _)
    · right
      obtain ⟨q, hq⟩ : ∃ q : ℤ, Nat.gcdB d 288 * w = 2 * q + 1 :=
        ⟨(Nat.gcdB d 288 * w) / 2, by omega⟩
      have hz : z + 288 = (d:ℤ) * (Nat.gcdA d 288 * w) + 576 * (q + 1) := by
        rw [hzz, hq]; ring
      rw [hz]
      exact dvd_add (dvd_mul_right _ _) (hz576.mul_right _)
  · rintro (h | h)
    · exact hleft.trans h
    · have h1 : ((Nat.gcd d 288 : ℕ) : ℤ) ∣ z + 288 := hleft.trans h
      have h2 := dvd_sub h1 hright
      simpa using h2

/-- The congruence identity behind the delta, for `e = gcd d 288` with `d ∣ 576`. -/
private theorem mod_split {d e : ℕ} (hd : d ∣ 576) (he : e = Nat.gcd d 288) (x : ℕ) :
    (x % e = 136 % e) ↔ (x % d = 136 % d ∨ x % d = 424 % d) := by
  simp only [mod_eq_iff_dvd, he]
  have h424 : ((424:ℕ):ℤ) - (x:ℤ) = (((136:ℕ):ℤ) - (x:ℤ)) + 288 := by push_cast; ring
  rw [h424]
  exact gcd_dvd_split hd _

/-- Hitting `136` modulo `gcd y 288` is hitting `136` or `424` modulo `gcd y 576`. -/
theorem gcd_lift (x y : ℕ) :
    (x % Nat.gcd y 288 = 136 % Nat.gcd y 288) ↔
      (x % Nat.gcd y 576 = 136 % Nat.gcd y 576 ∨ x % Nat.gcd y 576 = 424 % Nat.gcd y 576) := by
  have h288 : Nat.gcd 576 288 = 288 := Nat.gcd_eq_right (by norm_num)
  have he : Nat.gcd y 288 = Nat.gcd (Nat.gcd y 576) 288 := by
    rw [Nat.gcd_assoc, h288]
  exact mod_split (Nat.gcd_dvd_right y 576) he x

/-- The negated form: the delta conjunct is exactly `424 mod 576`. -/
theorem gcd_lift_ne (x y : ℕ) :
    (x % Nat.gcd y 288 ≠ 136 % Nat.gcd y 288) ↔
      (x % Nat.gcd y 576 ≠ 136 % Nat.gcd y 576 ∧ x % Nat.gcd y 576 ≠ 424 % Nat.gcd y 576) := by
  rw [ne_eq, ne_eq, ne_eq, gcd_lift, not_or]

private theorem avoids_eq (x y m r : ℕ) :
    TriplingIntervalChargedExcept.avoids (x,y) m r
      = decide (x % Nat.gcd y m ≠ r % Nat.gcd y m) := rfl

private theorem permit_eq (bl : List (ℕ × ℕ)) (x y : ℕ) :
    TriplingChargedClassRank.permit bl (x,y)
      = bl.all (fun c => TriplingIntervalChargedExcept.avoids (x,y) c.1 c.2) := rfl

private theorem free_eq (bl : List (ℕ × ℕ)) (n : ℕ) :
    TriplingChargedClassRank.Free bl n ↔ ∀ c ∈ bl, n % c.1 ≠ c.2 := Iff.rfl

private theorem rank_eq (bl : List (ℕ × ℕ)) (n : ℕ) :
    TriplingChargedClassRank.rank bl n
      = if TriplingChargedClassRank.Free bl n then n else 152*n := rfl

/-- The gate test at `(288,136)` splits into the two gate tests modulo 576. -/
theorem avoids_split (x y : ℕ) :
    TriplingIntervalChargedExcept.avoids (x,y) 288 136 = true ↔
      (TriplingIntervalChargedExcept.avoids (x,y) 576 136 = true ∧
        TriplingIntervalChargedExcept.avoids (x,y) 576 424 = true) := by
  simp only [avoids_eq, decide_eq_true_eq]
  exact gcd_lift_ne x y

/-- The mask delta: `m9` permits a form iff `m10` permits it and its values avoid `424 mod 576`. -/
theorem permit_nine_iff_ten (x y : ℕ) :
    TriplingChargedClassRank.permit maskNine (x,y) = true ↔
      TriplingChargedClassRank.permit maskTen (x,y) = true ∧
        x % Nat.gcd y 576 ≠ 424 % Nat.gcd y 576 := by
  simp only [permit_eq, maskNine, maskTen, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, avoids_eq, decide_eq_true_eq, ne_eq]
  rw [gcd_lift, not_or]
  tauto

/-- The same statement with both lists written out. -/
theorem permit_nine_iff_ten_explicit (x y : ℕ) :
    TriplingChargedClassRank.permit
        [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),
          (576,280)] (x,y) = true ↔
      TriplingChargedClassRank.permit
        [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(576,136),(576,172),
          (576,280)] (x,y) = true ∧
        x % Nat.gcd y 576 ≠ 424 % Nat.gcd y 576 :=
  permit_nine_iff_ten x y

/-- The Boolean form of the delta, for use as a classifier. -/
theorem permit_nine_eq (x y : ℕ) :
    TriplingChargedClassRank.permit maskNine (x,y) =
      (TriplingChargedClassRank.permit maskTen (x,y) &&
        (x % Nat.gcd y 576 != 424 % Nat.gcd y 576)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact permit_nine_iff_ten x y

/-! ## The delta at the level of numbers and of the rank -/

/-- `m9` charges exactly what `m10` charges, plus the class `424 mod 576`. -/
theorem free_nine_iff (n : ℕ) :
    TriplingChargedClassRank.Free maskNine n ↔
      (TriplingChargedClassRank.Free maskTen n ∧ n % 576 ≠ 424) := by
  simp only [free_eq, maskNine, maskTen, List.forall_mem_cons,
    List.not_mem_nil, false_implies, forall_const, ne_eq, and_true]
  omega

/-- The charged mark of the rank on the new class is `152*n`. -/
theorem rank_nine_charged {n : ℕ} (h : n % 576 = 424) :
    TriplingChargedClassRank.rank maskNine n = 152 * n := by
  rw [rank_eq, if_neg (fun hf => ((free_nine_iff n).mp hf).2 h)]

/-- Off the new class the two ranks agree. -/
theorem rank_nine_eq_ten {n : ℕ} (h : n % 576 ≠ 424) :
    TriplingChargedClassRank.rank maskNine n = TriplingChargedClassRank.rank maskTen n := by
  rw [rank_eq, rank_eq]
  by_cases hf : TriplingChargedClassRank.Free maskTen n
  · rw [if_pos ((free_nine_iff n).mpr ⟨hf, h⟩), if_pos hf]
  · rw [if_neg (fun h9 => hf ((free_nine_iff n).mp h9).1), if_neg hf]

#print axioms parent_progression_witness
#print axioms parent_progression
#print axioms lift_136
#print axioms gcd_lift
#print axioms gcd_lift_ne
#print axioms avoids_split
#print axioms permit_nine_iff_ten
#print axioms permit_nine_iff_ten_explicit
#print axioms permit_nine_eq
#print axioms free_nine_iff
#print axioms rank_nine_charged
#print axioms rank_nine_eq_ten

end CollatzConjecture.TriplingTwoThreeSixMaskDelta
