import Collatz.Community.Ledger.HeightOneLiteralRefinements

namespace CollatzConjecture.HeightOneRaw53CommonRefinement
open Function

/-- The signed row evaluates the original registered buyer on a linear parameter. -/
def degree (row : ℕ × ℕ) (i : ℕ) : ℕ := 3030740778559762+10968475320188928*(row.1+2^row.2*i)

def Sync (row : ℕ × ℕ) (h i : ℕ) : Prop :=
  shortcutStep^[h] (degree row i) = shortcutStep^[h] (9*degree row i-1)

theorem one (row : ℕ × ℕ) (t d z : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, Sync row h (t+2^d*3^z*(r+2^e*j)) := by
  obtain ⟨r,e,h,meet⟩ := HeightOneRelativeWords.buyer
    (row.1+2^row.2*t) (row.2+d) z
  refine ⟨r,e,h,fun j => ?_⟩
  have w : row.1+2^row.2*(t+2^d*3^z*(r+2^e*j)) =
      row.1+2^row.2*t+2^(row.2+d)*3^z*(r+2^e*j) := by rw [pow_add]; ring
  simp only [Sync,degree,w]
  exact meet j

private theorem later (row : ℕ × ℕ) (i h k : ℕ) (meet : Sync row h i) :
    Sync row (k+h) i := by
  unfold Sync at *
  rw [iterate_add_apply,iterate_add_apply,meet]

/-- All rows acquire their genuine ordinary meeting on one common inner ray,
with even the physical clock chosen uniformly over the rows and the lifts. -/
theorem simultaneous (rows : List (ℕ × ℕ)) (t d z : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, ∀ row ∈ rows, Sync row h (t+2^d*3^z*(r+2^e*j)) := by
  induction rows generalizing t d with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons row rest ih =>
    obtain ⟨r,e,h,head⟩ := one row t d z
    obtain ⟨s,f,k,tail⟩ := ih (t+2^d*3^z*r) (d+e)
    refine ⟨r+2^e*s,e+f,k+h,?_⟩
    intro j a ha
    rcases List.mem_cons.mp ha with atHead | atTail
    · subst a
      rw [show r+2^e*s+2^(e+f)*j=r+2^e*(s+2^f*j) by rw [pow_add]; ring]
      exact later row _ _ k (head (s+2^f*j))
    · rw [show t+2^d*3^z*(r+2^e*s+2^(e+f)*j) =
            (t+2^d*3^z*r)+2^(d+e)*3^z*(s+2^f*j) by simp only [pow_add]; ring]
      rw [Nat.add_comm k h]
      exact later a _ _ h (tail j a atTail)

/-- In signed-run order 13 through 65, the entries encode s=a+2^k i. -/
def rows : List (ℕ × ℕ) :=
  [(1,1), (2,2), (4,3), (0,4),
   (24,5), (8,6), (40,7), (232,8),
   (104,9), (872,10), (360,11), (1384,12),
   (3432,13), (15720,14), (23912,15), (7528,16),
   (40296,17), (236904,18), (367976,19), (105832,20),
   (1678696,21), (630120,22), (2727272,23), (6921576,24),
   (32087400,25), (48864616,26), (15310184,27), (82419048,28),
   (485072232,29), (216636776,30), (753507688,31), (1827249512,32),
   (3974733160,33), (16859635048,34), (8269700456,35), (25449569640,36),
   (128528784744,37), (197248261480,38), (334687214952,39), (59809308008,40),
   (1709076749672,41), (2808588377448,42), (609565121896,43), (5007611633000,44),
   (31395890699624,45), (13803704655208,46), (48988076744040,47), (260094309277032,48),
   (400831797632360,49), (682306774343016,50), (1245256727764328,51), (2371156634606952,52),
   (119356820921704,53)]

theorem count : rows.length=53 := by decide +kernel

private theorem labels {P : ℕ → Prop} (inv : ∀ b, P b ↔ P (shortcutStep b)) :
    ∀ h x, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (labels inv h _)

theorem original (t d z : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, ∀ row ∈ rows,
      let i := t+2^d*3^z*(r+2^e*j)
      Sync row h i ∧
        ∀ P : ℕ → Prop, (∀ b, P b ↔ P (shortcutStep b)) → (P (degree row i) ↔ P (9*degree row i-1)) := by
  obtain ⟨r,e,h,all⟩ := simultaneous rows t d z
  refine ⟨r,e,h,?_⟩
  intro j row member
  have hit := all j row member
  refine ⟨hit,?_⟩
  intro P inv
  have left := labels inv h (degree row (t+2^d*3^z*(r+2^e*j)))
  unfold Sync at hit
  rw [hit] at left
  exact left.trans (labels inv h _).symm

#print axioms count
#print axioms one
#print axioms simultaneous
#print axioms original
end CollatzConjecture.HeightOneRaw53CommonRefinement
