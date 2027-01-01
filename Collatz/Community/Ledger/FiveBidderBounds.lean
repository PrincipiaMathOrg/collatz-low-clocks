import Collatz.Community.Ledger.PowerOfferPriceCases
import Collatz.Community.Ledger.PowerHalfTable

/-!
# Five iterated bids with integer discounts

Based on the iteration of n-fac99a3810 and IteratedBidderFiveStage.
This version works directly on the natural minimum of actual bids.
No bidder functions, threshold hypotheses, or raw positivity estimates
are needed. The first stage uses the actual half table. The next four
may use any call tables satisfying the stated two bounds on calls.
-/
namespace CollatzConjecture.FiveBidderBounds
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536
open Row314CriticalTransfer (Active)
open Row314OwnTwoLift (OwnOne)

/-- A call table with its verified source row and expansion factor. -/
structure Gate (f : ℕ) where
  call : ℕ → ℕ → Prop
  guard : ∀ {v d : ℕ}, call v d → v%288=82 ∧ d < 2^f*v

variable {f : ℕ}

def Bids (G : Gate f) (s : ℕ) (C : ℕ → ℕ) (x k : ℕ) : Prop :=
  k=2^s*C x ∨ ∃ v,
    (Active C v ∧ G.call v x ∧ OwnOne x ∧ x < 2^s*v) ∧ k=2^s*C v-1

private theorem exists_choice (G : Gate f) (s : ℕ) (C : ℕ → ℕ) (x : ℕ) :
    ∃ k, Bids G s C x k := ⟨_,.inl rfl⟩

noncomputable def pick (G : Gate f) (s : ℕ) (C : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_choice G s C x)

noncomputable def cost (G : Gate f) (s : ℕ) (C : ℕ → ℕ) (x : ℕ) : ℕ :=
  pick G s C x ^ 2 + min x (pick G s C x)

theorem ceiling (G : Gate f) (s : ℕ) (C : ℕ → ℕ) (x : ℕ) :
    pick G s C x ≤ 2^s*C x := by
  classical
  exact Nat.find_min' (exists_choice G s C x) (.inl rfl)

private theorem chosen (G : Gate f) (s : ℕ) (C : ℕ → ℕ) (x : ℕ) :
    Bids G s C x (pick G s C x) := by
  classical
  exact Nat.find_spec (exists_choice G s C x)

/-- u/v is the leading coefficient. No negative powers or real casts. -/
def Lower (C : ℕ → ℕ) (u v d : ℕ) :=
  ∀ x : ℕ, x%288=82 → u*x^d ≤ v*C x

variable {s u v d a b : ℕ} {C : ℕ → ℕ}

/-- Keep 63/64 of each undiscounted amount. This pays for subtracting
    one whenever the amount is positive. Zero is harmless as well. -/
theorem pick_lower (G : Gate f) (hs : 6 ≤ s) (h : Lower C u v d) :
    Lower (pick G s C) (63*2^s*u) (64*v*(2^f)^d) d := by
  intro x rx
  obtain ⟨y,ry,xy,comp⟩ : ∃ y, y%288=82 ∧ x ≤ 2^f*y ∧ 63*(2^s*C y) ≤ 64*pick G s C x := by
    rcases chosen G s C x with e|⟨w,o,e⟩
    · exact ⟨x,rx,Nat.le_mul_of_pos_left _ (by positivity),by omega⟩
    obtain ⟨rw,lt⟩ := G.guard o.2.1
    refine ⟨w,rw,lt.le,?_⟩
    by_cases p : C w = 0
    · simp [p]
    have lb : 64 ≤ 2^s*C w :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    omega
  calc
    63*2^s*u*x^d ≤ 63*2^s*u*(2^f*y)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xy d)
    _ = 63*2^s*(2^f)^d*(u*y^d) := by rw [mul_pow]; ring
    _ ≤ 63*2^s*(2^f)^d*(v*C y) := Nat.mul_le_mul_left _ (h y ry)
    _ = (v*(2^f)^d)*(63*(2^s*C y)) := by ring
    _ ≤ (v*(2^f)^d)*(64*pick G s C x) := Nat.mul_le_mul_left _ comp
    _ = 64*v*(2^f)^d*pick G s C x := by ring

theorem Lower.scale (h : Lower C u v d) (pv : 0 < v) (le : a*v ≤ b*u) :
    Lower C a b d := by
  intro x hx
  apply Nat.le_of_mul_le_mul_left _ pv
  calc
    v*(a*x^d) = a*v*x^d := by ring
    _ ≤ b*u*x^d := Nat.mul_le_mul_right _ le
    _ = b*(u*x^d) := by ring
    _ ≤ b*(v*C x) := Nat.mul_le_mul_left _ (h x hx)
    _ = v*(b*C x) := by ring

theorem cost_lower (G : Gate f) (hs : 6 ≤ s) (h : Lower C u v d)
    (pv : 0 < v) (le : a*(64*v*(2^f)^d)^2 ≤ b*(63*2^s*u)^2) :
    Lower (cost G s C) a b (2*d) := by
  have h' : Lower (cost G s C) ((63*2^s*u)^2) ((64*v*(2^f)^d)^2) (2*d) := by
    intro x hx
    rw [mul_comm 2 d,pow_mul,← mul_pow]
    have e := Nat.pow_le_pow_left (pick_lower G hs h x hx) 2
    rw [mul_pow (64*v*(2^f)^d)] at e
    exact e.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact h'.scale (by positivity) le

/-- All four cost inequalities and the last key inequality on the
    entire source row. The stage-dependent size cutoffs are unnecessary. -/
theorem lower (A : Gate 54) (B : Gate 68) (G : Gate 87)
    (D : Gate 84) (E : Gate 88) (P : ℕ → ℕ) (base : Lower P 1 1 1) :
    Lower (cost A 72 P) (2^35) 1 2 ∧
    Lower (cost B 128 (cost A 72 P)) (2^55) 1 4 ∧
    Lower (cost G 128 (cost B 128 (cost A 72 P))) 1 (2^329) 8 ∧
    Lower (cost D 128 (cost G 128 (cost B 128 (cost A 72 P)))) 1 (2^1745) 16 ∧
    Lower (pick E 128 (cost D 128 (cost G 128 (cost B 128 (cost A 72 P))))) 1 (2^3025) 16 := by
  have h1 := cost_lower A (s:=72) (a:=63^2*2^36) (b:=64^2) (by decide) base
    (by decide) (by decide +kernel)
  have h2 := cost_lower B (s:=128) (a:=63^6*2^56) (b:=64^6) (by decide) h1
    (by decide) (by decide +kernel)
  have h3 := cost_lower G (s:=128) (a:=63^14) (b:=64^14*2^328) (by decide) h2
    (by decide) (by decide +kernel)
  have h4 := cost_lower D (s:=128) (a:=63^30) (b:=64^30*2^1744) (by decide) h3
    (by decide) (by decide +kernel)
  have h5 := (pick_lower E (s:=128) (by decide) h4).scale
    (a:=1) (b:=2^3025) (by decide +kernel) (by decide +kernel)
  exact ⟨h1.scale (by decide +kernel) (by decide +kernel),
    h2.scale (by decide +kernel) (by decide +kernel),
    h3.scale (by decide +kernel) (by decide +kernel),
    h4.scale (by decide +kernel) (by decide +kernel),h5⟩
section
set_option exponentiation.threshold 65536

private theorem pick_upper {f k x u : ℕ} (G : Gate f) (s : ℕ) {P : ℕ → ℕ}
    (h : P x < 2^k * u) : pick G s P x < 2^(s+k) * u := by
  rw [pow_add, mul_assoc]
  exact (ceiling G s P x).trans_lt (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide)))

/-- A cost squares the bound for the selected value, and the gap of
    one below its integer bound already pays for the minimum. -/
private theorem cost_upper {f k m x : ℕ} (G : Gate f) (s : ℕ) {P : ℕ → ℕ}
    (px : 0 < x) (h : P x < 2^k * x^m) :
    cost G s P x < 2^((s+k)*2) * x^(m*2) := by
  have hl := pick_upper G s h
  have hp : 0 < 2^(s+k) * x^m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos px)
  let t := pick G s P x
  let W := 2^(s+k)*x^m
  have lt : t < W := hl
  rw [pow_mul,pow_mul,← mul_pow]
  change t^2+min x t < W^2
  calc
    t^2+min x t ≤ t^2+t := Nat.add_le_add_left (min_le_right _ _) _
    _ = t*(t+1) := by ring
    _ ≤ t*W := Nat.mul_le_mul_left t lt
    _ < W^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right lt hp

theorem upper (A : Gate 54) (B : Gate 68) (C : Gate 87) (D : Gate 84) (E : Gate 88)
    (P : ℕ → ℕ) {x : ℕ} (px : 0 < x) (h : P x < 2^2121*x) :
    pick E 128 (cost D 128 (cost C 128 (cost B 128 (cost A 72 P)))) x < 2^37008*x^16 := by
  have h₀ : P x < 2^2121*x^1 := by rwa [pow_one]
  have h₁ : cost A 72 P x < 2^4386*x^2 := cost_upper A 72 px h₀
  have h₂ : cost B 128 (cost A 72 P) x < 2^9028*x^4 := cost_upper B 128 px h₁
  have h₃ : cost C 128 (cost B 128 (cost A 72 P)) x < 2^18312*x^8 :=
    cost_upper C 128 px h₂
  have h₄ : cost D 128 (cost C 128 (cost B 128 (cost A 72 P))) x < 2^36880*x^16 :=
    cost_upper D 128 px h₃
  exact pick_upper E 128 h₄

theorem comparison {x y a b : ℕ} (ha : a < 2^37008*x^16) (hb : y^16 ≤ 2^3025*b)
    (gap : 2^40033*x^16 ≤ y^16) : a < b := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^3025)
  calc
    _ < 2^3025 * (2^37008*x^16) := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))
    _ = 2^40033*x^16 := by rw [← mul_assoc, ← pow_add]
    _ ≤ y^16 := gap
    _ ≤ _ := hb

theorem gap_of_ratio {x y : ℕ} (h : 2^2503*x ≤ y) : 2^40033*x^16 ≤ y^16 := by
  apply le_trans _ (Nat.pow_le_pow_left h 16)
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))

end

open PowerOfferPriceCases (price price_ge_iff price_eq_of_marked_not_eligible)
open PowerThreadPair (Marked)
open PowerOfferPriceCases (Eligible)

theorem base_price : Lower price 1 1 1 := by
  intro x row
  rw [one_mul,one_mul,pow_one]
  by_cases h : Marked x ∧ ¬Eligible x
  · exact (price_eq_of_marked_not_eligible h.1 h.2).ge
  exact (Nat.le_mul_of_pos_left x (by decide : 0 < 2^49)).trans ((price_ge_iff row).mpr h)

/-- Each table bounds the actual called address by its expansion
    factor times a source in the required residue class. -/
def half : Gate 54 where
  call := fun v x => v%1152=82 ∧ PowerHalfTable.Call v x
  guard := by
    intro v x h
    have row := h.1
    exact ⟨by omega,(PowerHalfTable.at_call h.2).2.1⟩

noncomputable abbrev c1 := cost half 72 price
noncomputable abbrev c2 (B : Gate 68) := cost B 128 c1
noncomputable abbrev c3 (B : Gate 68) (G : Gate 87) := cost G 128 (c2 B)
noncomputable abbrev c4 (B : Gate 68) (G : Gate 87) (D : Gate 84) := cost D 128 (c3 B G)
noncomputable abbrev finalKey (B : Gate 68) (G : Gate 87) (D : Gate 84) (E : Gate 88) :=
  pick E 128 (c4 B G D)
noncomputable abbrev finalCost (B : Gate 68) (G : Gate 87) (D : Gate 84) (E : Gate 88) :=
  cost E 128 (c4 B G D)

variable (B : Gate 68) (G : Gate 87) (D : Gate 84) (E : Gate 88)

theorem five_lower {x : ℕ} (row : x%288=82) :
    2^35*x^2 ≤ c1 x ∧ 2^55*x^4 ≤ c2 B x ∧
    x^8 ≤ 2^329*c3 B G x ∧ x^16 ≤ 2^1745*c4 B G D x ∧
    x^16 ≤ 2^3025*finalKey B G D E x := by
  obtain ⟨a,b,c,d,e⟩ := lower half B G D E price base_price
  exact ⟨by simpa only [one_mul] using a x row,
    by simpa only [one_mul] using b x row,by simpa only [one_mul] using c x row,
    by simpa only [one_mul] using d x row,by simpa only [one_mul] using e x row⟩

theorem helper_upper {x : ℕ} (px : 0 < x) (h : price x < 2^2121*x) :
    finalKey B G D E x < 2^37008*x^16 := upper half B G D E price px h

/-- Sufficient price comparison for a single call. -/
theorem helper_below {x y : ℕ} (px : 0 < x) (h : price x < 2^2121*x)
    (row : y%288=82) (gap : 2^40033*x^16 ≤ y^16) :
    finalCost B G D E x < finalCost B G D E y := by
  have lt := comparison (helper_upper B G D E px h) (five_lower B G D E row).2.2.2.2 gap
  let a := finalKey B G D E x
  let b := finalKey B G D E y
  change a^2 + min x a < b^2 + min y b
  have lo := Nat.pow_le_pow_left (show a+1 ≤ b from lt) 2
  rw [show (a+1)^2=a^2+2*a+1 by ring] at lo
  have := min_le_right x a
  omega

#print axioms lower
#print axioms upper
#print axioms five_lower
#print axioms helper_upper
#print axioms helper_below

theorem direct_key :
    pick half 72 price = PowerOfferPriceCases.key half.call := rfl

#print axioms direct_key
end CollatzConjecture.FiveBidderBounds
