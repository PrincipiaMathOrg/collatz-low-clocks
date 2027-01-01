import Collatz.Ledger.HLScopeStack

/-! # Activating an arbitrary finite number of earlier slopes -/

namespace CollatzConjecture.HLScopeTies

open HLPriority HLScopeFilter HLScopeTerminal HLRestartPrice
open HLScopeDecay
open HLScopeMirror (Row stages stages_stable Fixed escape_fixed)

variable {x e f g P K : Seq} {r U C d j a A n : ℕ} {L : List Test}

theorem Mark.retain (h : Mark e a) (p : Above e f) : Mark f a := by
  obtain ⟨z,m,t⟩ := h
  exact ⟨z,m,p.1 (fieldTest (2*z)) (field_prefix (mul_ne_zero two_ne_zero m.nz)) t⟩

theorem row_mark (h : Row e r U C d j) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ∃ f, Above e f ∧ Mark f r := by
  obtain ⟨z,g,_,p,b,w⟩ := h.gain hx u
  exact ⟨g,b,z,p.1,w⟩

def Denies (K e : Seq) (U d : ℕ) :=
  ∀ {x b}, Marks x e → HasUnboundedOrbit (x 0) → U ≤ b*d →
    ¬ Levels (Mark e) ((K b+4)*b) (4*K b*b+1)

def Target (K e : Seq) := ∃ r U C d j, Row e r U C d j ∧ Denies K e U d

def Supply (K e : Seq) :=
  ∀ {f}, Above e f → ∀ A : ℕ, ∃ g r U C d j,
    Above f g ∧ Row g r U C d j ∧ Denies K g U d ∧ A < r

theorem Supply.levels (s : Supply K e) (p : Above e f) (A n : ℕ) :
    ∃ g, Above f g ∧ Levels (Mark g) A n := by
  induction n generalizing f A with
  | zero =>
    obtain ⟨x,hx,u⟩ := p.2
    exact ⟨f,Above.refl hx u,Levels.nil _⟩
  | succ n ih =>
    obtain ⟨g,r,U,C,d,j,t,c,_,l⟩ := s p A
    obtain ⟨x,hx,u⟩ := t.2
    obtain ⟨g',p',m⟩ := row_mark c hx u
    obtain ⟨w,v,h⟩ := ih (p.trans (t.trans p')) r
    exact ⟨w,t.trans (p'.trans v),Levels.cons l (m.retain v) h⟩

theorem limit (p : Above e f) (c : Row f r U C d j) (K : Seq) :
    ∃ g N, Above f g ∧ ∀ {w R u c d j}, Above g w →
      Row w R u c d j → Denies K w u d → R ≤ N := by
  obtain ⟨y,hy,uy⟩ := p.2
  by_contra! no
  have s : Supply K f := fun {g} v N => by
    obtain ⟨w,R,u,c,d,j,t,m,k,l⟩ := no g N v
    exact ⟨w,R,u,c,d,j,t,m,k,l⟩
  let B := U+r*j
  have den := c.win.strong.lower hy (Nat.add_pos_left c.pu _) c.win.bounded
  obtain ⟨g,t,h⟩ := s.levels (Above.refl hy uy) ((K B+4)*B) (4*K B*B+1)
  obtain ⟨w,R,u,c',d',j',v,m,k,gt⟩ := s t 0
  obtain ⟨x,hx,ux⟩ := v.2
  have le := m.win.weak.ratio (den.retain (t.trans v).1)
  have cap : u ≤ B*d' := (Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ c.pj)).trans le
  exact k hx ux cap (h.mono (fun _ _ r => r.retain v))

theorem no_above (h : Compared L x e) (st : Stable L) (mem : barrier (Target K) ∈ L)
    (v : Above e f) : ¬ Target K f := by
  rintro ⟨r,U,C,D,J,c,b⟩
  obtain ⟨g,N,t,k⟩ := limit v c K
  apply close h st mem v t (stages_stable N) _ ⟨r,U,C,D,J,c,b⟩
  intro w p a
  obtain ⟨a,u,c,d,j,row,deny⟩ := a
  obtain ⟨x',hx',ux'⟩ := p.2
  have F0 : Fixed a w := ⟨u,c,d,j,row⟩
  have m : barrier (Fixed a) ∈ stages N :=
    List.mem_map.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le (k p row deny)),rfl⟩
  obtain ⟨g',a',b'⟩ := escape_fixed hx' ux' F0
  exact ⟨_,m,fun no => no (Above.refl hx' ux') F0,g',a',b'⟩

theorem no_tail (h : Compared L x e) (st : Stable L) (mem : barrier (Target K) ∈ L)
    (i : ℕ) : ¬ Target K (fun n => e (i+n)) :=
  no_above h st mem ⟨HLAllPrimes.shift _ i,_,HLScopeCommon.shift h.marks i,
    HLScopeCommon.unb_shift h.marks h.escapes i⟩

#print axioms row_mark
#print axioms Supply.levels
#print axioms limit
#print axioms no_above
#print axioms no_tail

end CollatzConjecture.HLScopeTies
