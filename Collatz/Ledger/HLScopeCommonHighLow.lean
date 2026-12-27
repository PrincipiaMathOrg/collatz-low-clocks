import Collatz.Ledger.HLScopeCommon

/-!
# High-low sources at the common weighted minimum

The second odd mark of the 8+4S-S² schedule has score (33/32)K.
Its new deficits are a bounded integer lift, so the new weight pays.
-/

namespace CollatzConjecture.HLScopeCommon

open HLScopeFilter HLScopeLift HLScopeLagScore

variable {x e : ℕ → ℕ}

def visitorDate (e : ℕ → ℕ) (i : ℕ) := date e i + 3 + (2-e (i+1))

theorem visitor_inc (hx : Marks x e) (g : HighLow e) : StrictMono (visitorDate e) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold visitorDate
  rw [date]
  have := g i
  have := hx.pos i
  have := hx.pos (i+1)
  omega

theorem visitor_lift (hx : Marks x e) (g : HighLow e) :
    Lift (fun i => visitorDate e (i+1) - visitorDate e i) := by
  refine ⟨fun i => 2 - (e i : ℤ),1,fun i => ?_,fun i => ?_⟩
  · dsimp only
    have := g i
    have := hx.pos i
    omega
  · dsimp only
    have inc := visitor_inc hx g (Nat.lt_succ_self i)
    unfold visitorDate at inc ⊢
    rw [date] at inc ⊢
    change date e i + 3 + (2-e (i+1)) < date e i + e i + 3 + (2-e (i+2)) at inc
    have := (g (i+1)).1
    have := (g (i+2)).1
    change (2:ℤ) - e i + (2 - e (i+1)) +
      ↑(date e i + e i + 3 + (2-e (i+2)) - (date e i + 3 + (2-e (i+1)))) =
      2 - e (i+2) + 2
    omega

def vp : Terms := [(0,8),(1,4)]
def vq : Terms := [(2,1)]

theorem visitor (hx : Marks x e) (g : HighLow e) :
    Schedule x e vp vq 2 1 (visitorDate e) := by
  refine ⟨hx,by simp [Fits,vp],by simp [Fits,vq],by decide,by decide,visitor_inc hx g,?_,?_⟩
  · intro i
    have h := hx.pos i
    have h' := hx.pos (i+1)
    have u := g i
    have v := g (i+1)
    simp only [vp,vq,dot,power,visitorDate,Nat.add_zero,one_mul,date,pow_add]
    rcases (show e (i+1)=2 ∨ e (i+1)=1 ∧ e i=2 by omega) with t|⟨t,k⟩
    · rw [t]
      norm_num
      ring
    · rw [t,k]
      norm_num
      ring
  · simp [Nat.ModEq,Nat.mod_one]

theorem opening_highLow (hm : Least (x 0)) (hx : Marks x e) (g : HighLow e) :
    e 0=1 ∧ e 1=2 ∧ e 2=1 := by
  have b : date e 1 < 2 := by
    by_contra! bad
    have v := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bad).trans
      (hm.critical_date hx 1)
    norm_num at v
  have a : date e 3 < 5 := by
    by_contra! bad
    have v := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bad).trans
      (hm.critical_date hx 3)
    norm_num at v
  change 0 + e 0 < 2 at b
  change 0 + e 0 + e 1 + e 2 < 5 at a
  have := hx.pos 0
  have := hx.pos 2
  have u := g 0
  norm_num at u
  omega

theorem no_highLow (hm : Least (x 0)) (hx : Marks x e) : ¬ HighLow e := by
  intro g
  obtain ⟨a,b,c⟩ := opening_highLow hm hx g
  have d0 : visitorDate e 0 = 3 := by
    change 0 + 3 + (2-e 1) = 3
    rw [b]
  have d1 : visitorDate e 1 = 5 := by
    change 0+e 0+3+(2-e 2) = 5
    rw [a,c]
  let y := value x e vp vq 1 (visitorDate e)
  let f (i : ℕ) := visitorDate e (i+1) - visitorDate e i
  have s := visitor hx g
  have adm := s.admissible hm.pos hm.escapes
  have hy : Marks y f := adm.output
  have uy : HasUnboundedOrbit (y 0) := adm.unbounded hm.escapes
  have ly : Light (y 0) := ⟨y,f,rfl,hy,visitor_lift hx g⟩
  apply hm.pay_light (highLow_heavy hx hm.escapes g) (light_shift hy 1 ly)
    (pos_shift hy 1) (unb_shift hy uy 1)
  have d : date f 1=2 := by
    change 0+(visitorDate e 1-visitorDate e 0)=2
    rw [d1,d0]
  rw [score_shift hy uy 1,d]
  have u := s.score hm.pos hm.escapes
  rw [d0] at u
  change (20:ℝ) * shortcutLimitScore (x 0) =
    9 * shortcutLimitScore (x 0) + ((1:ℝ)*2^3) * shortcutLimitScore (y 0) at u
  linarith [hm.score_pos]

#print axioms visitor_lift
#print axioms visitor
#print axioms opening_highLow
#print axioms no_highLow

end CollatzConjecture.HLScopeCommon
