import Collatz.Ledger.HLRestartMachine

/-!
# Finite pair tests and concatenated words

The pair certificate permits different edges with the same residue,
provided such paths cannot meet again while observing the same labels.
Word tables can be checked on small sets of possible boundary states.
-/

namespace CollatzConjecture.HLRestartPairs

open HLScopeFilter HLPriority HLPrimePacket HLRestartDyadic
open HLRestartMachine HLRestartDecode HLGridBound

variable {Q J : Type} {e f x : Seq} {D : Machine Q} {q : ℕ → Q}
  {k l r s : ℕ} {R : List (Q × Q)}

def Separates (D : Machine Q) (k : ℕ) (R : List (Q × Q)) : Prop :=
  (∀ t, ∀ a ∈ D.rows t, ∀ b ∈ D.rows t,
    a.output % 2^k = b.output % 2^k → a=b ∨ (a.next,b.next) ∈ R) ∧
  (∀ p ∈ R, p.1 ≠ p.2 ∧ ∀ a ∈ D.rows p.1, ∀ b ∈ D.rows p.2,
    a.output % 2^k = b.output % 2^k → (a.next,b.next) ∈ R)

theorem Separates.decode (h : Separates D k R) (a : Run D q e f) :
    Decode q e (fun i => f i % 2^k) := by
  intro i j n left right obs
  have avoid (d : ℕ) (b : d ≤ n) : (q (i+d),q (j+d)) ∉ R := by
    intro v
    have reach (m : ℕ) (t : d+m ≤ n) : (q (i+(d+m)),q (j+(d+m))) ∈ R := by
      induction m with
      | zero => exact v
      | succ m ih =>
        exact ((h.2 _ (ih (by omega))).2 _ (a _) _ (a _) (obs _ t))
    have w := reach (n-d) (by omega)
    rw [Nat.add_sub_of_le b] at w
    exact (h.2 _ w).1 right
  have step (d : ℕ) (m : d<n) (v : q (i+d) = q (j+d)) :
      e (i+d)=e (j+d) ∧ q (i+d+1)=q (j+d+1) := by
    have p := a (i+d)
    rw [v] at p
    rcases h.1 _ _ p _ (a (j+d)) (obs d m) with t|t
    · exact ⟨congrArg Row.input t,congrArg Row.next t⟩
    exact (avoid (d+1) m t).elim
  have st (d : ℕ) (m : d ≤ n) : q (i+d)=q (j+d) := by
    induction d with
    | zero => exact left
    | succ d ih => exact (step d m (ih (by omega))).2
  exact fun d m => (step d m (st d m.le)).1

theorem Separates.entry [Finite Q] (h : Separates D (k+1) R)
    (v : Valid D l) (a : Run D q e f) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (b : D.denom=2^r*3^s) : Available (Good k) := by
  obtain ⟨n,y,hy⟩ := v.visitor a hx u b
  have free := HLRestartDecode.free (h:=e) (fun _ _ => HLScopeLift.distinct hx u) (h.decode a)
  have t : Good k (drop f n) := free.tail n
  exact ⟨y,drop f n,hy,unbounded hy t,t⟩

def advance (D : Machine Q) (A : List Q) (d : ℕ) : List Q :=
  A.flatMap fun i => ((D.rows i).filter (fun v => v.input == d)).map Row.next

def ends (D : Machine Q) (A : List Q) : List ℕ → List Q
  | [] => A
  | d :: l => ends D (advance D A d) l

theorem end_read {A : List Q} {w : List ℕ} {t : Q} (p : t ∈ ends D A w) :
    ∃ u ∈ A, Reads D u w t := by
  induction w generalizing A with
  | nil => exact ⟨t,p,.nil _⟩
  | cons d w ih =>
    obtain ⟨v,a,b⟩ := ih (A:=advance D A d) p
    obtain ⟨u,g,h⟩ := List.mem_flatMap.mp a
    obtain ⟨⟨z,l,y⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,c⟩ := List.mem_filter.mp m
    have eq : z=d := by simpa using c
    subst z
    exact ⟨u,g,.cons e b⟩

abbrev Menu (J : Type) := J → List (List ℕ × J)

inductive Allowed (M : Menu J) : J → List ℕ → Prop where
  | nil (i : J) : Allowed M i []
  | cons {i j : J} {w l : List ℕ}
      (step : (w,j) ∈ M i) (tail : Allowed M j l) : Allowed M i (w++l)

def Simulates (D : Machine Q) (M : Menu J) (U : J → List Q) (head tail : List ℕ)
    (start : J) (a b : Q) : Prop :=
  (∀ t ∈ U start, t ∈ ends D [a] head) ∧
  (∀ i, b ∈ ends D (U i) tail ∧ ∀ v ∈ M i, ∀ t ∈ U v.2, t ∈ ends D (U i) v.1)

theorem Simulates.read {M : Menu J} {U : J → List Q} {head tail w : List ℕ}
    {start : J} {a b : Q} (h : Simulates D M U head tail start a b)
    (p : Allowed M start w) : Reads D a (head ++ (w ++ tail)) b := by
  have from_state {j l} (v : Allowed M j l) : ∃ u ∈ U j, Reads D u (l ++ tail) b := by
    induction v with
    | nil i => exact end_read (h.2 i).1
    | @cons i j w l step _ ih =>
      obtain ⟨t,g,m⟩ := ih
      obtain ⟨u,q,z⟩ := end_read ((h.2 i).2 (w,j) step t g)
      rw [List.append_assoc]
      exact ⟨u,q,z.append m⟩
  obtain ⟨t,g,m⟩ := from_state p
  obtain ⟨u,q,z⟩ := end_read (h.1 t g)
  have eq : u=a := by simpa using q
  subst u
  exact z.append m

#print axioms Separates.decode
#print axioms Separates.entry
#print axioms end_read
#print axioms Simulates.read

theorem rotate {P U : List ℕ → Prop} {head : List ℕ}
    (h : Concatenation P e)
    (split : ∀ w, P w → ∃ v, w = head ++ v ∧ U (v ++ head)) :
    Concatenation U (drop e head.length) := by
  obtain ⟨c,z,a⟩ := h
  refine ⟨c,z,?_⟩
  intro i
  obtain ⟨w,p,lt,b,d⟩ := a i
  obtain ⟨v,rfl,r⟩ := split w p
  obtain ⟨w',p',_,b',_⟩ := a (i+1)
  obtain ⟨v',rfl,_⟩ := split w' p'
  simp only [List.length_append] at d lt
  refine ⟨v++head,r,by rw [List.length_append]; omega,?_,by rw [List.length_append]; omega⟩
  intro n bound
  simp only [List.length_append] at bound
  unfold drop
  by_cases u : n < v.length
  · have k := b (head.length+n) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at k
    simp only [Nat.add_sub_cancel_left] at k
    rw [List.getElem_append_left u,show head.length+(c i+n)=c i+(head.length+n) by omega]
    exact k
  have k := b' (n-v.length) (by rw [List.length_append]; omega)
  rw [List.getElem_append_left (by omega : n-v.length < head.length)] at k
  rw [List.getElem_append_right (by omega),
    show head.length+(c i+n)=c (i+1)+(n-v.length) by omega]
  exact k

#print axioms rotate

end CollatzConjecture.HLRestartPairs
