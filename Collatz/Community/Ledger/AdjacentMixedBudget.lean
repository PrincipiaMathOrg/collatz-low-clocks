import Collatz.Community.Ledger.AdjacentSmoothTransport

/- A mixed run can pay for the last 54 returns even if no other pair
   of short returns occurs consecutively. The price ratio is explicit. -/
namespace CollatzConjecture.AdjacentMixedBudget
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192

/-- d is the displacement in the comparison at 1+d and 2+d. -/
inductive Run : ℕ → ℕ → ℕ → ℕ → Prop where
  | finish (d : ℕ) : Run d d 0 0
  | short {v d a b} : Run (3*v) d a b → Run (4*v) d (a+1) b
  | long {v d a b} : Run (9*v) d a b → Run (2+32*v) d a (b+1)

theorem contraction {x d a b : ℕ} (run : Run x d a b) :
    4^a*32^b*d ≤ 3^a*9^b*x := by
  induction run with
  | finish => simp
  | @short v d a b f ih =>
    rw [pow_succ 4,pow_succ 3]
    exact (show _ = 4*(4^a*32^b*d) by ring).le.trans
      ((Nat.mul_le_mul_left 4 ih).trans_eq (by ring))
  | @long v d a b f ih =>
    rw [pow_succ 32,pow_succ 9]
    calc
      _ = 32*(4^a*32^b*d) := by ring
      _ ≤ 32*(3^a*9^b*(9*v)) := Nat.mul_le_mul_left _ ih
      _ = 3^a*(9^b*9)*(32*v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x d a b : ℕ} (run : Run x d a b) : Near P x ↔ Near P d := by
  induction run with
  | finish => rfl
  | @short v d a b f ih => exact (shrink inv 1 v).trans ih
  | @long v d a b f ih =>
    refine Iff.trans ?_ ih
    have l := shortcutLabel_add_two_pow_mul inv 5 3 v
    have r := shortcutLabel_add_two_pow_mul inv 5 4 v
    rw [show shortcutStep^[5] 3=1 by decide,show shortcutOddCount 5 3=2 by decide] at l
    rw [show shortcutStep^[5] 4=2 by decide,show shortcutOddCount 5 4=2 by decide] at r
    unfold Near
    rw [← add_assoc,← add_assoc]
    exact iff_congr l r

/-- Pricing depends on a single address across every lift of the cofactor. -/
def D (t : ℕ) := donor (729*t)
theorem address (t : ℕ) :
    D t%576=82 ∧ D t%4608≠946 ∧ ((D t%419904)-82)/576=365 := by
  unfold D donor index b9
  omega

def Enough (e a b : ℕ) := 4*2^e*D 1*(3^a*9^b) < 13*(4^a*32^b)*4^54

theorem budget {x d w e a b : ℕ} (hw : 0<w) (size : 13*d ≤ 4*x)
    (run : Run d (4^54*w) a b) (ok : Enough e a b) : 2^e*D w < x := by
  have c := contraction run
  have affine : D w ≤ D 1*w := by unfold D donor b9 index; omega
  apply Nat.lt_of_mul_lt_mul_left (a:=4*(3^a*9^b))
  calc
    _ ≤ 4*(3^a*9^b)*(2^e*(D 1*w)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ affine)
    _ = (4*2^e*D 1*(3^a*9^b))*w := by ring
    _ < (13*(4^a*32^b)*4^54)*w := Nat.mul_lt_mul_of_pos_right ok hw
    _ = 13*(4^a*32^b*(4^54*w)) := by ring
    _ ≤ 13*(3^a*9^b*d) := Nat.mul_le_mul_left _ c
    _ = 3^a*9^b*(13*d) := by ring
    _ ≤ 3^a*9^b*(4*x) := Nat.mul_le_mul_left _ size
    _ = _ := by ring

/-- rate is any positive lower bound for the price per unit at x.
    The only upper bound needed is on the final donor. -/
theorem mixed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {x d w e a b rate : ℕ}
    (prior : ∀ c, 0<c → c%9=1 → W c<W x → Q P c)
    (reduce : Q P x ↔ Near P d) (hw : 0<w) (size : 13*d ≤ 4*x)
    (run : Run d (4^54*w) a b) (ok : Enough e a b)
    (pos : 0<rate) (floor : rate*x≤W x) (cap : W (D w)≤rate*(2^e*D w)) : Q P x := by
  have cheap := cap.trans_lt ((Nat.mul_lt_mul_of_pos_left (budget hw size run ok) pos).trans_le floor)
  have ready := prior (D w) (by unfold D donor b9; omega) (by unfold D donor b9; omega) cheap
  rw [reduce,transport inv run,shrink inv]
  change Q P (donor (729*w)) at ready
  rw [show 3^54*w=K*(729*w) by unfold K; ring]
  exact (reindex inv _).mp ready

theorem room9 (j : ℕ) : 13*(48339+59049*j) ≤ 4*b9 j := by unfold b9; omega
theorem room7 {u j : ℕ} (h : 45737+59049*j=2+8*u) : 13*(3*u) ≤ 4*b7 j := by unfold b7; omega
theorem room6 {u j : ℕ} (h : 2900+59049*j=4+16*u) : 13*(3*u) ≤ 4*b6 j := by unfold b6; omega

theorem levels : Enough 0 0 0 ∧ Enough 98 237 0 ∧ Enough 98 0 54 ∧
    Enough 458 1104 0 ∧ Enough 458 0 251 ∧ Enough 1137 2740 0 ∧ Enough 1137 0 622 := by
  unfold Enough D donor b9 index
  decide +kernel

theorem stretch {e a b : ℕ} (en : Enough e a b) (n : ℕ) : Enough e (a+n) b := by
  unfold Enough at *
  rw [pow_add 3,pow_add 4]
  calc
    _ = (4*2^e*D 1*(3^a*9^b))*3^n := by ring
    _ < (13*(4^a*32^b)*4^54)*3^n :=
      Nat.mul_lt_mul_of_pos_right en (by positivity)
    _ ≤ (13*(4^a*32^b)*4^54)*4^n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)
    _ = _ := by ring

/-- Each long return saves at least as much as four short ones in the budget. -/
theorem exchange {e a b : ℕ} (en : Enough e (a+4*b) 0) : Enough e a b := by
  unfold Enough at *
  rw [pow_zero,pow_zero,mul_one,mul_one,pow_add 3,pow_add 4,pow_mul,pow_mul] at en
  apply Nat.lt_of_mul_lt_mul_left (a:=(3^4)^b)
  calc
    _ = (4*2^e*D 1*(3^a*(3^4)^b))*9^b := by ring
    _ < (13*(4^a*(4^4)^b)*4^54)*9^b :=
      Nat.mul_lt_mul_of_pos_right en (by positivity)
    _ = (13*4^a*4^54)*((4^4*9)^b) := by rw [mul_pow]; ring
    _ ≤ (13*4^a*4^54)*((3^4*32)^b) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) b)
    _ = _ := by rw [mul_pow]; ring

theorem all_short (a w : ℕ) : Run (4^(a+54)*w) (4^54*(3^a*w)) a 0 := by
  induction a generalizing w with
  | zero => simp; exact .finish _
  | succ a ih =>
    rw [show a+1+54=(a+54)+1 by omega,pow_succ' 4,mul_assoc,pow_succ 3,mul_assoc (3^a)]
    apply Run.short
    rw [mul_left_comm 3]; exact ih (3*w)

/-- Abstracting the three possible per-unit prices at a live even row.
    Shield and Discounted are arbitrary predicates. -/
def PriceAt (G : ℕ → ℕ) (L t : ℕ) :=
  t=1 ∨ t=L*2^30 ∨ t=L*2^(96+32*min 15 (G 365))

theorem donor_rate {G : ℕ → ℕ} {L t : ℕ} (g : G 365=1) (p : PriceAt G L t)
    (cap : L≤2^330) : t≤2^458 := by
  rcases p with rfl|rfl|rfl
  · decide
  · omega
  · rw [g]; norm_num; omega

theorem sufficient {a b : ℕ} (h : 1104 ≤ a+4*b) : Enough 458 a b := by
  apply exchange
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
  rw [hn]
  exact stretch levels.2.2.2.1 n

/-- 1158 consecutive short returns are sufficient under the single-address
    price bound. Mixed runs above can use a much shorter final block. -/
theorem direct {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {x d w : ℕ}
    (prior : ∀ c, 0<c → c%9=1 → W c<W x → Q P c)
    (reduce : Q P x ↔ Near P d) (hw : 0<w) (size : 13*d ≤ 4*x)
    (form : d=4^1158*w) (floor : x≤W x) (cap : ∀ t, W (D t)≤2^458*D t) :
    Q P x := by
  subst d
  apply mixed inv prior reduce (w:=3^1104*w) (by positivity) size (all_short 1104 w)
    levels.2.2.2.1 (rate:=1) (by decide)
  · simpa only [one_mul]
  · simpa only [one_mul] using cap (3^1104*w)

#print axioms sufficient
#print axioms donor_rate
#print axioms direct

#print axioms address
#print axioms mixed
#print axioms levels
end CollatzConjecture.AdjacentMixedBudget
