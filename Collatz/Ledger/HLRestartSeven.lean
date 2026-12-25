import Collatz.Ledger.HLHighLanguage
import Collatz.Ledger.HLRestartRoute

/-!
# Scale 7 with unit, triple, paired and arbitrarily high tokens

Allow free concatenation of 1, 3, a positive run of 2s followed
by 5 or by 4 1, and the non-singleton choices (including 3)
prefixed any number of times by 4 E 1 4 1 with independent E≥3.
At the combined minimum this language cannot have unbounded gaps
or arbitrarily isolated 3s. Each token determines the signed offset
at its entrance. The next token determines the allowed outgoing lag.
-/

namespace CollatzConjecture.HLRestartSeven

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLGridBound HLPrimePacket
open HLHighLanguage HLForcedReset HLRestartRoute
open HLRestartMachine (WordAt Concatenation)
open HLRestartCenter (core)
open HLRestartSpike (Pure)

inductive Port where
  | flat
  | three
  | two

def floor : Port → ℕ
  | .flat => 2
  | .three => 3
  | .two => 4

def site : Port → ℕ → State
  | .flat,s => (s,3)
  | .three,s => (s,5)
  | .two,s => (s,9)

inductive Token : Port → List ℕ → Prop where
  | unit : Token .flat [1]
  | three : Token .three [3]
  | five (n : ℕ) : Token .two (List.replicate (n+1) 2 ++ [5])
  | four (n : ℕ) : Token .two (List.replicate (n+1) 2 ++ [4,1])
  | high {p : Port} {E : ℕ} {w : List ℕ} (ne : p ≠ .flat) (big : 3 ≤ E)
      (tail : Token p w) : Token .three (4::E::1::4::1::w)

def Block (w : List ℕ) : Prop := ∃ p, Token p w

abbrev Read := Steps 7 1 13

variable {v p : Port} {m s E : ℕ} {w : List ℕ}

theorem single (l : floor v ≤ m) :
    Edge 7 1 13 (floor v,3) 1 (site v m) := by
  cases v <;> norm_num [Edge,floor,site] at * <;> omega

theorem triple (l : floor v ≤ m) :
    Edge 7 1 13 (floor v+2,5) 3 (site v m) := by
  cases v <;> norm_num [Edge,floor,site] at * <;> omega

theorem last_five (l : floor v ≤ m) :
    Edge 7 1 13 (floor v+4,13) 5 (site v m) := by
  cases v <;> norm_num [Edge,floor,site] at * <;> omega

theorem twos (n : ℕ) (l : 4 ≤ s) :
    ∃ t, 4 ≤ t ∧ Read (t,9) (List.replicate (n+1) 2) (s,13) := by
  have last : Edge 7 1 13 (5,9) 2 (s,13) := by norm_num [Edge]; omega
  cases n with
  | zero => exact ⟨5,by decide,.cons last (.nil _)⟩
  | succ n =>
    refine ⟨4,by decide,?_⟩
    rw [show n.succ+1=n+2 by omega,List.replicate_add]
    have lp : Read (4,9) (List.replicate n 2) (4,9) :=
      Steps.loop (by unfold Edge; decide) _
    exact lp.append (.cons (by unfold Edge; decide) (.cons last (.nil _)))

theorem reset (ne : p ≠ .flat) (big : 3 ≤ E) (l : floor p ≤ s) :
    Read (3,5) [4,E,1,4,1] (site p s) := by
  refine .cons (v:=(2,1)) (by unfold Edge; decide) ?_
  refine .cons (v:=(0,0)) (by norm_num [Edge]; omega) ?_
  refine .cons (v:=(6,-3)) (by unfold Edge; decide) ?_
  refine .cons (v:=(floor p,3)) ?_ (.cons (single l) (.nil _))
  cases p <;> first | contradiction | unfold Edge floor; decide

theorem Token.complete (h : Token p w) (v : Port) :
    ∃ s, floor p ≤ s ∧ ∀ m, floor v ≤ m → Read (site p s) w (site v m) := by
  induction h with
  | unit =>
    exact ⟨floor v,by cases v <;> decide,fun _ l => .cons (single l) (.nil _)⟩
  | three =>
    exact ⟨floor v+2,by cases v <;> decide,fun _ l => .cons (triple l) (.nil _)⟩
  | five n =>
    obtain ⟨t,l,u⟩ := twos (s:=floor v+4) n (by omega)
    exact ⟨t,l,fun _ z => u.append (.cons (last_five z) (.nil _))⟩
  | four n =>
    obtain ⟨t,l,u⟩ := twos (s:=4) n (by decide)
    have e : Edge 7 1 13 (4,13) 4 (floor v,3) := by
      cases v <;> unfold Edge floor <;> decide
    exact ⟨t,l,fun _ z => u.append (.cons e (.cons (single z) (.nil _)))⟩
  | high ne big _ ih =>
    obtain ⟨s,l,t⟩ := ih
    exact ⟨3,le_rfl,fun m z => (reset ne big l).append (t m z)⟩

#print axioms single
#print axioms triple
#print axioms last_five
#print axioms twos
#print axioms reset
#print axioms Token.complete

variable {x e y f : Seq} {L : List Test}

/-- Chart boundaries need not agree globally. It suffices to
prescribe one compatible boundary at every individual cut. -/
theorem sequence {a b C : ℕ} {c : Seq} {t : ℕ → State} (z : c 0=0)
    (block : ∀ i, ∃ v, Steps a b C (t i) v (t (i+1)) ∧ 0 < v.length ∧
      WordAt e (c i) v ∧ c (i+1)=c i+v.length) :
    ∃ q : ℕ → State, q 0=t 0 ∧ ∀ i, Edge a b C (q i) (e i) (q (i+1)) := by
  let U (i : ℕ) (s : State) := ∃ v j,
    Steps a b C s v (t j) ∧ WordAt e i v ∧ c j = i+v.length
  have start : U 0 (t 0) := ⟨[],0,.nil _,by simp [WordAt],z⟩
  apply live U start
  intro i s a₁
  obtain ⟨digit,l,j,p,w,g⟩ : ∃ digit l j, Steps a b C s (digit::l) (t j) ∧
      WordAt e i (digit::l) ∧ c j = i+(digit::l).length := by
    obtain ⟨v,j,p,w,g⟩ := a₁
    cases v with
    | cons digit l => exact ⟨digit,l,j,p,w,g⟩
    | nil =>
      cases p
      simp only [List.length_nil,Nat.add_zero] at g
      obtain ⟨v,p,u,r,h⟩ := block j
      rw [g] at r h
      cases v with
      | nil => simp at u
      | cons digit l => exact ⟨digit,l,j+1,p,r,h⟩
  cases p with
  | cons edge tail =>
    have v := w 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at v
    rw [←v] at edge
    refine ⟨_,edge,l,j,tail,?_,?_⟩
    · intro n hn
      have q := w (n+1) (by simpa using hn)
      simpa only [List.getElem_cons_succ,show i+(n+1)=i+1+n by omega] using q
    rw [g,List.length_cons]
    omega

theorem run (h : Concatenation Block e) :
    ∃ q : ℕ → State, ∀ i, Edge 7 1 13 (q i) (e i) (q (i+1)) := by
  obtain ⟨c,z,b⟩ := h
  choose w ok nz word next using b
  choose p token using fun i => (show ∃ u, Token u (w i) from ok i)
  choose s lo step using fun i => (token i).complete (p (i+1))
  let t i := site (p i) (s i)
  have paths (i : ℕ) : Read (t i) (w i) (t (i+1)) := step i _ (lo (i+1))
  obtain ⟨q,_,v⟩ := sequence z (fun i => ⟨w i,paths i,nz i,word i,next i⟩)
  exact ⟨q,v⟩

theorem realize (h : Concatenation Block e) :
    ∃ f s D, Path e f s D 7 1 0 13 := by
  obtain ⟨q,w⟩ := run h
  let s : Seq := fun i => (q i).1
  let D : ℕ → ℤ := fun i => (q i).2
  let f : Seq := fun i => s (i+1)+e i-s i
  have p (i : ℕ) : s i < s (i+1)+e i := (w i).2.2.1
  refine ⟨f,s,D,by decide,by decide,fun i => Nat.sub_pos_of_lt (p i),
    fun i => (w i).1,fun i => (w i).2.1,?_,?_⟩
  · intro i
    unfold f
    have := p i
    omega
  intro i
  simpa only [s,D,pow_zero,mul_one] using (w i).2.2.2

theorem no_kept (h : Preferred (test 6) L x e) (m : test 6 ∈ L)
    (k : keep (tests L) e f) (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (active : Active 6 f) (p : Concatenation Block f) : False := by
  obtain ⟨g,s,D,path⟩ := realize p
  have price : 6*core.val 1 < core.val 7 := by
    rw [core.unit,HLRestartCenter.core_fix (by decide : ¬2 ∣ 7) (by decide)]
    decide
  exact HLRestartRoute.no_kept h m k hy u active price (by decide) path
    (q:=1) (t:=0) (by decide) (by simp)

theorem no_tail (h : Preferred (test 6) L x e) (m : test 6 ∈ L) (i : ℕ)
    (active : ¬ Bounded (drop e i) ∨ Pure (drop e i) 3) :
    ¬ Concatenation Block (drop e i) := by
  apply no_kept h m (keep_tail _ _ i) (HLScopeCommon.shift h.min.marks i)
    (HLScopeCommon.unb_shift h.min.marks h.min.escapes i)
  refine active.imp_right (fun t => ⟨3,?_,t⟩)
  rw [show (2:ℕ)^3-2=2*3 by decide,core.mul _ _ (by decide) (by decide),
    HLRestartCenter.core_two,HLRestartCenter.core_three]
  decide

#print axioms sequence
#print axioms run
#print axioms realize
#print axioms no_kept
#print axioms no_tail

end CollatzConjecture.HLRestartSeven
