import Collatz.Community.Ledger.TriplingProfile214Renormalization



namespace PrincipiaOneFamily.HelperRankPrice

def multiplier : ℕ := 1769481

theorem multiplier_ge_two : 2 ≤ multiplier := by decide

/-- Cofactor renormalization paid at its worst allowed rank price.  A
nonnegative affine offset only helps. No cheap-set membership is used. -/
theorem cofactor_price {L H D T offset Q Q' m : ℕ} (positiveH : 0<H)
    (crest : D*m+offset=H*Q) (helper : Q'=T*m)
    (ratio : L*H*T≤D) : L*Q'≤Q := by
  have scaled : H*(L*Q')≤H*Q := by
    calc
      H*(L*Q') = (L*H*T)*m := by rw [helper]; ring
      _ ≤ D*m := Nat.mul_le_mul_right m ratio
      _ ≤ H*Q := by omega
  exact Nat.le_of_mul_le_mul_left scaled positiveH

/-- At physical parents B=(8Q−2)/27, the negative constant term makes
the wallet strictly smaller, even when the cofactor comparison is weak. -/
theorem physical_parent_price {L B B' Q Q' : ℕ} (large : 2≤L)
    (parent : 27*B+2=8*Q) (helper : 27*B'+2=8*Q')
    (price : L*Q'≤Q) : L*B'<B := by
  have scaled := congrArg (fun n : ℕ => L*n) helper
  have numerator := Nat.mul_le_mul_left 8 price
  have wallet : 27*(L*B')+2*L≤27*B+2 := by nlinarith only [scaled,numerator,parent]
  omega

theorem helper_price_of_ratio {L H D T offset B B' Q Q' m : ℕ}
    (large : 2≤L) (positiveH : 0<H)
    (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : D*m+offset=H*Q) (helper : Q'=T*m)
    (ratio : L*H*T≤D) : L*B'<B :=
  physical_parent_price large parent physicalHelper (cofactor_price positiveH crest helper ratio)

/-- The same helper is valid in original Below for every rank bounded by
L times face value, including sparse ranks in which it is not cheap. -/
theorem rank_helper_price {V : ℕ → ℕ} {L B B' : ℕ}
    (dominated : ∀ c, V c≤L*c) (atParent : V B=B) (paid : L*B'<B) :
    V B'<V B := by
  rw [atParent]
  exact (dominated B').trans_lt paid

theorem rank_helper_price_of_floor {V : ℕ → ℕ} {L B B' : ℕ}
    (dominated : ∀ c, V c≤L*c) (floorAtParent : B≤V B) (paid : L*B'<B) :
    V B'<V B :=
  (dominated B').trans_lt (paid.trans_le floorAtParent)

/-- Once L*2^(a+n)<3^n holds, every greater exponent satisfies it.
The argument uses multiplication by2 versus multiplication by3. -/
theorem ratio_persists {L a n₀ : ℕ} (base : L*2^(a+n₀)<3^n₀)
    {n : ℕ} (height : n₀≤n) : L*2^(a+n)<3^n := by
  induction n, height using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    rw [show a+(n+1)=(a+n)+1 by omega,pow_succ,pow_succ]
    calc
      L*(2^(a+n)*2) = (L*2^(a+n))*2 := by ring
      _ < 3^n*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ < 3^n*3 := Nat.mul_lt_mul_of_pos_left (by decide) (pow_pos (by decide) _)

theorem phase1_base : multiplier*2^(27+82)<3^82 := by decide +kernel
theorem complement_base : multiplier*2^(16+68)<3^68 := by decide +kernel

theorem phase1_ratio {τ : ℕ} (height : 82≤τ) : multiplier*2^(27+τ)<3^τ :=
  ratio_persists phase1_base height

theorem complement_ratio {r : ℕ} (height : 68≤r) : multiplier*2^(16+r)<3^r :=
  ratio_persists complement_base height

theorem phase1_helper_price {τ B B' Q Q' m : ℕ}
    (height : 82≤τ) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^τ*m+14914901=2^27*Q) (helper : Q'=2^τ*m) :
    multiplier*B'<B := by
  apply helper_price_of_ratio multiplier_ge_two (by positivity) parent physicalHelper crest helper
  have ratio := (phase1_ratio height).le
  simpa only [pow_add,mul_assoc] using ratio

theorem complement_helper_price {r B B' Q Q' m : ℕ}
    (height : 68≤r) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^r*m+87551=2^17*Q) (helper : Q'=2^(r-1)*m) :
    multiplier*B'<B := by
  apply helper_price_of_ratio multiplier_ge_two (by positivity) parent physicalHelper crest helper
  have exponent : 17+(r-1)=16+r := by omega
  have ratio := (complement_ratio height).le
  rw [←exponent,pow_add] at ratio
  simpa only [mul_assoc] using ratio

theorem phase1_rank_helper {V : ℕ → ℕ} {τ B B' Q Q' m : ℕ}
    (dominated : ∀ c, V c ≤ multiplier*c) (atParent : V B=B)
    (height : 82≤τ) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^τ*m+14914901=2^27*Q) (helper : Q'=2^τ*m) : V B'<V B :=
  rank_helper_price dominated atParent (phase1_helper_price height parent physicalHelper crest helper)

theorem complement_rank_helper {V : ℕ → ℕ} {r B B' Q Q' m : ℕ}
    (dominated : ∀ c, V c ≤ multiplier*c) (atParent : V B=B)
    (height : 68≤r) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^r*m+87551=2^17*Q) (helper : Q'=2^(r-1)*m) : V B'<V B :=
  rank_helper_price dominated atParent (complement_helper_price height parent physicalHelper crest helper)

/-- The subtraction-free exponent form used by the actual complement
receiver: r=53+t, so the bound r≥68 is exactly t≥15. -/
theorem complement_shifted_rank_helper {V : ℕ → ℕ} {t B B' Q Q' m : ℕ}
    (dominated : ∀ c, V c ≤ multiplier*c) (atParent : V B=B)
    (height : 15≤t) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^(53+t)*m+87551=2^17*Q) (helper : Q'=2^(52+t)*m) : V B'<V B := by
  have exponent : (53+t)-1=52+t := by omega
  apply complement_rank_helper (r:=53+t) dominated atParent (by omega) parent physicalHelper crest
  simpa only [exponent] using helper

#print axioms helper_price_of_ratio
#print axioms ratio_persists
#print axioms phase1_rank_helper
#print axioms complement_rank_helper
#print axioms complement_shifted_rank_helper

end PrincipiaOneFamily.HelperRankPrice


namespace PrincipiaOneFamily.HelperRankPrice

/-- The complement's worst-rank price is already affordable at63. -/
theorem complement_base63 : multiplier*2^(16+63)<3^63 := by decide +kernel

/-- This only identifies the edge of the stated leading-ratio criterion;
it is not a claim that no different proof can handle r=62. -/
theorem complement_ratio62_fails : ¬multiplier*2^(16+62)<3^62 := by decide +kernel

theorem complement_ratio63 {r : ℕ} (height : 63≤r) : multiplier*2^(16+r)<3^r :=
  ratio_persists complement_base63 height

theorem complement_helper_price63 {r B B' Q Q' m : ℕ}
    (height : 63≤r) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^r*m+87551=2^17*Q) (helper : Q'=2^(r-1)*m) :
    multiplier*B'<B := by
  apply helper_price_of_ratio multiplier_ge_two (by positivity) parent physicalHelper crest helper
  have exponent : 17+(r-1)=16+r := by omega
  have ratio := (complement_ratio63 height).le
  rw [←exponent,pow_add] at ratio
  simpa only [mul_assoc] using ratio

theorem complement_rank_helper63 {V : ℕ → ℕ} {r B B' Q Q' m : ℕ}
    (dominated : ∀ c, V c ≤ multiplier*c) (atParent : V B=B)
    (height : 63≤r) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^r*m+87551=2^17*Q) (helper : Q'=2^(r-1)*m) : V B'<V B :=
  rank_helper_price dominated atParent (complement_helper_price63 height parent physicalHelper crest helper)

theorem complement_shifted_rank_helper10 {V : ℕ → ℕ} {t B B' Q Q' m : ℕ}
    (dominated : ∀ c, V c ≤ multiplier*c) (atParent : V B=B)
    (height : 10≤t) (parent : 27*B+2=8*Q) (physicalHelper : 27*B'+2=8*Q')
    (crest : 3^(53+t)*m+87551=2^17*Q) (helper : Q'=2^(52+t)*m) : V B'<V B := by
  have exponent : (53+t)-1=52+t := by omega
  apply complement_rank_helper63 (r:=53+t) dominated atParent (by omega) parent physicalHelper crest
  simpa only [exponent] using helper

#print axioms complement_base63
#print axioms complement_shifted_rank_helper10

end PrincipiaOneFamily.HelperRankPrice


namespace CollatzConjecture.TriplingProfile214Renormalization

open TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem phase1_rank_relay_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) → (P x ↔ P 1))
    (k q w t m : Nat) (hw : 0 < w) (hm : 0 < m) (threshold : 16 ≤ t)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) → (P c ↔ P (9 * c - 1)))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ (120 + q) * w))
    (admit : (2 ^ (66 + t) * m) % 243 = 34) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  obtain ⟨j, helperProfile⟩ := physical_coordinate (2 ^ (66 + t) * m) admit
    (power_even (66 + t) m (Nat.lt_add_right _ (by decide : 0 < 66)))
  have parent : 27 * (144 * k + 10) + 2 = 8 * (2 ^ (120 + q) * w) := by
    nlinarith only [profile]
  have helperParent : 27 * (144 * j + 10) + 2 = 8 * (2 ^ (66 + t) * m) := by
    nlinarith only [helperProfile]
  have hp := PrincipiaOneFamily.HelperRankPrice.phase1_rank_helper dominated atParent
    (show 82 ≤ 66 + t by omega) parent helperParent crest rfl
  rw [atParent] at hp
  exact phase1_relay_of_interval L interval k q w t m j hw hm dominated atParent original
    profile mark crest (by simpa only [Nat.mul_assoc] using helperProfile) hp

theorem complement_rank_relay_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) → (P x ↔ P 1))
    (k q w t m : Nat) (hw : 0 < w) (hm : 0 < m) (threshold : 10 ≤ t)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) → (P c ↔ P (9 * c - 1)))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ (120 + q) * w))
    (admit : (2 ^ (52 + t) * m) % 243 = 34) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  obtain ⟨j, helperProfile⟩ := physical_coordinate (2 ^ (52 + t) * m) admit
    (power_even (52 + t) m (Nat.lt_add_right _ (by decide : 0 < 52)))
  have parent : 27 * (144 * k + 10) + 2 = 8 * (2 ^ (120 + q) * w) := by
    nlinarith only [profile]
  have helperParent : 27 * (144 * j + 10) + 2 = 8 * (2 ^ (52 + t) * m) := by
    nlinarith only [helperProfile]
  have hp := PrincipiaOneFamily.HelperRankPrice.complement_shifted_rank_helper10 dominated atParent
    threshold parent helperParent crest rfl
  rw [atParent] at hp
  exact complement_relay_of_interval L interval k q w t m j hw hm dominated atParent original
    profile mark crest (by simpa only [Nat.mul_assoc] using helperProfile) hp

#print axioms phase1_rank_relay_of_interval
#print axioms complement_rank_relay_of_interval

end CollatzConjecture.TriplingProfile214Renormalization


namespace CollatzConjecture.TriplingProfile214Renormalization

open TriplingProfile214CompensatedReceiver


theorem phase1_rank_relay {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k q w t m : Nat) (hw : 0 < w) (hm : 0 < m) (threshold : 16 ≤ t)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ (120 + q) * w))
    (admit : (2 ^ (66 + t) * m) % 243 = 34) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  exact phase1_rank_relay_of_interval (ordinary_of_shortcut_invariant hp)
    (fun C x px fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hp (fun _ _ _ => le_rfl) gates px fee)
    k q w t m hw hm threshold dominated atParent below profile mark crest admit


theorem canonical_phase1_rank_relay {V : Nat → Nat}
    (k q w t m : Nat) (hw : 0 < w) (hm : 0 < m) (threshold : 16 ≤ t)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V ReachesOne (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ (120 + q) * w))
    (admit : (2 ^ (66 + t) * m) % 243 = 34) :
    ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89) := by
  exact phase1_rank_relay reachesOne_invariant k q w t m hw hm threshold dominated atParent below
    profile mark crest admit


#print axioms phase1_rank_relay
#print axioms canonical_phase1_rank_relay


theorem complement_rank_relay {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k q w t m : Nat) (hw : 0 < w) (hm : 0 < m) (threshold : 10 ≤ t)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ (120 + q) * w))
    (admit : (2 ^ (52 + t) * m) % 243 = 34) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  exact complement_rank_relay_of_interval (ordinary_of_shortcut_invariant hp)
    (fun C x px fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hp (fun _ _ _ => le_rfl) gates px fee)
    k q w t m hw hm threshold dominated atParent below profile mark crest admit


theorem canonical_complement_rank_relay {V : Nat → Nat}
    (k q w t m : Nat) (hw : 0 < w) (hm : 0 < m) (threshold : 10 ≤ t)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V ReachesOne (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ (120 + q) * w))
    (admit : (2 ^ (52 + t) * m) % 243 = 34) :
    ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89) := by
  exact complement_rank_relay reachesOne_invariant k q w t m hw hm threshold dominated atParent below
    profile mark crest admit


#print axioms complement_rank_relay
#print axioms canonical_complement_rank_relay


end CollatzConjecture.TriplingProfile214Renormalization
