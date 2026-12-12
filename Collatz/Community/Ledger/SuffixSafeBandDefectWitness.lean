import Collatz.Community.Ledger.SuffixSafeBandGate
import Collatz.Community.Ledger.TriplingSparseRowZero

namespace CollatzConjecture.SuffixSafeWallet.FiniteBall

/-- One reverse step in a graph containing every actual wallet dart.
The unchanged vertex permits padding a shorter walk. -/
def neighbors (x : ℕ) : List ℕ :=
  [x, shortcutStep x, 2*x,
   if x%3=2 then (2*x-1)/3 else x,
   if x%144=10 then 9*x-1 else x,
   if x%1296=89 then (x+1)/9 else x]

private theorem ordinary (x : ℕ) (pos : 0 < x) : x ∈ neighbors (shortcutStep x) := by
  by_cases even : Even x
  · have out : shortcutStep x=x/2 := by simp [shortcutStep,even]
    have rem := Nat.even_iff.mp even
    rw [out]
    suffices h : x=2*(x/2) by simp [neighbors,h.symm]
    omega
  · have out : shortcutStep x=(3*x+1)/2 := by simp [shortcutStep,even]
    have rem : x%2 ≠ 0 := fun h => even (Nat.even_iff.mpr h)
    have guard : ((3*x+1)/2)%3=2 := by omega
    have eq : (2*((3*x+1)/2)-1)/3=x := by omega
    simp [out,neighbors,guard,eq]

private theorem back_gate (B : ℕ) (pos : 0 < B) (profile : B%144=10) :
    B ∈ neighbors (9*B-1) := by
  have guard : (9*B-1)%1296=89 := by omega
  have eq : (9*B-1+1)/9=B := by omega
  simp [neighbors,guard,eq]

theorem dart_mem {x y : ℕ} (d : Dart x y) : x ∈ neighbors y := by
  cases d with
  | forward c =>
    cases c with
    | ordinary n pos => exact ordinary n pos
    | gate B pos sparse =>
        exact back_gate B pos (TriplingOneFamilySparseRequests.sparse_profile sparse)
  | backward c =>
    cases c with
    | ordinary n pos => change shortcutStep n ∈ neighbors n; simp [neighbors]
    | gate B pos sparse =>
        change 9*B-1 ∈ neighbors B
        simp [neighbors,TriplingOneFamilySparseRequests.sparse_profile sparse]

private def compact : List ℕ → List ℕ
  | [] => []
  | a::xs => (compact xs).insert a

@[simp] private theorem mem_compact (x : ℕ) (xs : List ℕ) : x ∈ compact xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [compact]
  | cons a as ih => simp [compact,ih]

def ball (z : ℕ) : ℕ → List ℕ
  | 0 => [z]
  | n+1 => compact ((ball z n).flatMap neighbors)

private theorem grow {x y z n : ℕ} (h : y ∈ ball z n) (e : x ∈ neighbors y) :
    x ∈ ball z (n+1) := by
  rw [ball,mem_compact]
  exact List.mem_flatMap.mpr ⟨y,h,e⟩

private theorem center (z n : ℕ) : z ∈ ball z n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact grow ih (by simp [neighbors])

/-- An exclusion from the finite ball is a lower bound for all literal walks,
even when arbitrarily many affordable gates are permitted. -/
theorem covers (n : ℕ) {x z : ℕ} (p : Walk x z) (h : p.length ≤ n) : x ∈ ball z n := by
  induction n generalizing x with
  | zero =>
    cases p with
    | nil => simp [ball]
    | cons e tail => simp [Walk.length] at h
  | succ n ih =>
    cases p with
    | nil => exact center _ _
    | cons e tail =>
        exact grow (ih tail (by simpa only [Walk.length,Nat.add_le_add_iff_right] using h)) (dart_mem e)


private def flip {x y : ℕ} : Dart x y → Dart y x
  | .forward c => .backward c
  | .backward c => .forward c

private def reverse {x y : ℕ} : Walk x y → Walk y x
  | .nil z => .nil z
  | .cons d tail => BandGate.join (reverse tail) (.cons (flip d) (.nil _))

private theorem reverse_length {x y : ℕ} (p : Walk x y) : (reverse p).length=p.length := by
  induction p with
  | nil => rfl
  | cons d tail ih => simp only [reverse,BandGate.join_length,Walk.length,ih]

private theorem cut (a b : ℕ) {x y : ℕ} (p : Walk x y) (h : p.length≤a+b) :
    ∃ z, (∃ q : Walk x z, q.length≤a) ∧ (∃ r : Walk z y, r.length≤b) := by
  induction a generalizing x with
  | zero => exact ⟨x,⟨.nil _,by simp [Walk.length]⟩,⟨p,by omega⟩⟩
  | succ a ih =>
    cases p with
    | nil => exact ⟨y,⟨Walk.nil y,by simp [Walk.length]⟩,⟨Walk.nil y,by simp [Walk.length]⟩⟩
    | cons d tail =>
      have small : tail.length≤a+b := by change tail.length+1≤a+1+b at h; omega
      obtain ⟨w,⟨q,hq⟩,hr⟩ := ih tail small
      exact ⟨w,⟨.cons d q,by change q.length+1≤a+1; omega⟩,hr⟩

theorem midpoint {x y a b : ℕ} (p : Walk x y) (h : p.length≤a+b) :
    ∃ z ∈ ball x a, z ∈ ball y b := by
  obtain ⟨z,⟨u,hu⟩,⟨v,hv⟩⟩ := cut a b p h
  exact ⟨z,covers a (reverse u) (by rwa [reverse_length]),covers b v hv⟩

theorem lower_bound {x y a b : ℕ}
    (disjoint : (ball x a).all (fun z => !((ball y b).contains z))=true)
    (p : Walk x y) : a+b < p.length := by
  by_contra! h
  obtain ⟨z,left,right⟩ := midpoint p h
  have no := List.all_eq_true.mp disjoint z left
  simp [right] at no

end CollatzConjecture.SuffixSafeWallet.FiniteBall

namespace CollatzConjecture.SuffixSafeWallet.BandDefectWitness
open BandGate

private theorem sparse154 : TriplingMersenneSupport.S 154 :=
  TriplingMersenneSupport.sparse_of_row_zero _ (by decide) (by decide) (by decide +kernel)

private theorem sparseBand : TriplingMersenneSupport.S 286863130 :=
  TriplingMersenneSupport.sparse_of_row_zero _ (by decide) (by decide) (by decide +kernel)

private def fast : Walk 2078 1 := (.cons (Dart.backward (.ordinary 1385 (by decide))) (.cons (Dart.backward (.gate 154 (by decide) sparse154)) (.cons (Dart.forward (.ordinary 154 (by decide))) (.cons (Dart.forward (.ordinary 77 (by decide))) (.cons (Dart.forward (.ordinary 116 (by decide))) (.cons (Dart.forward (.ordinary 58 (by decide))) (.cons (Dart.forward (.ordinary 29 (by decide))) (.cons (Dart.forward (.ordinary 44 (by decide))) (.cons (Dart.forward (.ordinary 22 (by decide))) (.cons (Dart.forward (.ordinary 11 (by decide))) (.cons (Dart.forward (.ordinary 17 (by decide))) (.cons (Dart.forward (.ordinary 26 (by decide))) (.cons (Dart.forward (.ordinary 13 (by decide))) (.cons (Dart.forward (.ordinary 20 (by decide))) (.cons (Dart.forward (.ordinary 10 (by decide))) (.cons (Dart.forward (.ordinary 5 (by decide))) (.cons (Dart.forward (.ordinary 8 (by decide))) (.cons (Dart.forward (.ordinary 4 (by decide))) (.cons (Dart.forward (.ordinary 2 (by decide))) (Walk.nil 1))))))))))))))))))))

private def slow : Walk 1039 1 := .cons (Dart.backward (.ordinary 2078 (by decide))) fast

private def access : Walk 2078 286863130 := (.cons (Dart.backward (.ordinary 1385 (by decide))) (.cons (Dart.backward (.ordinary 2770 (by decide))) (.cons (Dart.backward (.ordinary 5540 (by decide))) (.cons (Dart.backward (.ordinary 11080 (by decide))) (.cons (Dart.backward (.ordinary 22160 (by decide))) (.cons (Dart.backward (.ordinary 14773 (by decide))) (.cons (Dart.backward (.ordinary 29546 (by decide))) (.cons (Dart.backward (.ordinary 59092 (by decide))) (.cons (Dart.backward (.ordinary 118184 (by decide))) (.cons (Dart.backward (.ordinary 236368 (by decide))) (.cons (Dart.backward (.ordinary 472736 (by decide))) (.cons (Dart.backward (.ordinary 945472 (by decide))) (.cons (Dart.backward (.ordinary 1890944 (by decide))) (.cons (Dart.backward (.ordinary 1260629 (by decide))) (.cons (Dart.backward (.ordinary 2521258 (by decide))) (.cons (Dart.backward (.ordinary 5042516 (by decide))) (.cons (Dart.backward (.ordinary 10085032 (by decide))) (.cons (Dart.backward (.ordinary 20170064 (by decide))) (.cons (Dart.backward (.ordinary 40340128 (by decide))) (.cons (Dart.backward (.ordinary 80680256 (by decide))) (.cons (Dart.backward (.ordinary 53786837 (by decide))) (.cons (Dart.backward (.ordinary 107573674 (by decide))) (.cons (Dart.backward (.ordinary 215147348 (by decide))) (.cons (Dart.backward (.ordinary 143431565 (by decide))) (.cons (Dart.backward (.ordinary 286863130 (by decide))) (Walk.nil 286863130))))))))))))))))))))))))))

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem fastSafe : fast.safe := by
  norm_num [fast,Walk.safe,Walk.allBelow,Dart.col,Column.price,cutoff,Column.input,Column.output,shortcutStep]

private theorem slowSafe : slow.safe := by
  norm_num [slow,fast,Walk.safe,Walk.allBelow,Dart.col,Column.price,cutoff,Column.input,Column.output,shortcutStep]

private theorem outside (p : Walk 1039 1) : 19 < p.length :=
  FiniteBall.lower_bound (a:=9) (b:=10) (by decide +kernel) p

theorem exact_distances (R : Reachability) : distance R 1039=20 ∧ distance R 2078=19 := by
  have up₁ := distance_le R (by decide : 0<1039) slow slowSafe
  have up₂ := distance_le R (by decide : 0<2078) fast fastSafe
  change distance R 1039 ≤ 20 at up₁
  change distance R 2078 ≤ 19 at up₂
  obtain ⟨p,hp,len⟩ := minimizing_walk R (n:=1039) (by decide)
  obtain ⟨q,hq,qlen⟩ := minimizing_walk R (n:=2078) (by decide)
  have a := outside p
  have b := outside (.cons (Dart.backward (.ordinary 2078 (by decide))) q)
  change 19 < q.length+1 at b
  omega

theorem accessible : TriplingMersenneSupport.S 286863130 ∧
    cutoff 1039 ≤ 286863130 ∧ 286863130 < cutoff (2*1039) ∧
    ∃ p : Walk (2*1039) 286863130, p.length=25 ∧ p.safe ∧
      p.allBelow (cutoff 1039) ∧ verticesAbove 1039 p := by
  refine ⟨sparseBand,by decide,by decide,access,rfl,?_,?_,?_⟩ <;>
    norm_num [access,verticesAbove,Walk.safe,Walk.allBelow,Dart.col,Column.price,cutoff,Column.input,Column.output,shortcutStep]


/-- The uniform statement for accessible band gates needs at least one extra dart. -/
theorem allowance_pos (R : Reachability) (D : ℕ)
    (allow : ∀ m B, 0 < m → TriplingMersenneSupport.S B →
      cutoff m ≤ B → B < cutoff (2*m) →
      (∃ p : Walk (2*m) B, p.safe ∧ p.allBelow (cutoff m) ∧ verticesAbove m p) →
      distance R m ≤ distance R (2*m) + D) : 0 < D := by
  obtain ⟨sp,lo,hi,p,_,hs,hb,ha⟩ := accessible
  have h := allow 1039 286863130 (by decide) sp lo hi ⟨p,hs,hb,ha⟩
  have e := exact_distances R
  change distance R 1039 ≤ distance R 2078 + D at h
  omega

/-- At this even column the sum of endpoint weights is exactly three times the input weight. -/
theorem weight_ratio (R : Reachability) :
    weight R 2078 + weight R 1039 = 3 * weight R 2078 := by
  obtain ⟨a,b⟩ := exact_distances R
  unfold weight
  rw [a,b]
  decide

end CollatzConjecture.SuffixSafeWallet.BandDefectWitness
