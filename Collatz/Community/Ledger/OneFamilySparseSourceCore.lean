import Collatz.Community.Ledger.OneFamilyReductionCore
import Collatz.Community.Ledger.OneFamilySparseBaseStandalone

/-! Combined source-aware sparse certificate core. All four component proofs
passed isolated local kernel checks before this dependency-bound bundle.
Only import lines are removed below; definitions and proofs are unchanged. -/

/-! Exact, source-aware requests for the accepted one-family alphabet.
This generic module imports only the actual accepted arithmetic Core.
Its own Request structure is transported to the canonical sparse RequestRay
by a separate data adapter; no canonical API is shadowed here.
-/
namespace CollatzConjecture.OneFamilySparseSourceChecker
open OneFamilyReduction
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

structure Request where
  sourceBase : ℕ
  sourceStride : ℕ
  parentBase : ℕ
  parentStride : ℕ
deriving DecidableEq

abbrev State := ℕ × ℕ × ℕ
abbrev Q (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)
def source (r : Request) (t : ℕ) : ℕ := r.sourceBase+r.sourceStride*t
def parent (r : Request) (t : ℕ) : ℕ := r.parentBase+r.parentStride*t

/-- Comparisons are supplied only at requests of this exact physical source.
No gate at a different source or arbitrary smaller parent is assumed. -/
def Calls (P : ℕ → Prop) (R : Array Request) (n : ℕ) : Prop :=
  ∀ r∈R.toList, ∀ t, source r t = n → Q P (parent r t)

theorem request_mem_of_lookup {R : Array Request} {i : ℕ} {r : Request}
    (h : R[i]? = some r) : r∈R.toList :=
  Array.mem_toList_iff.mpr (Array.mem_iff_getElem?.mpr ⟨i,h⟩)

/-- For a primitive letter the last two app fields are its SINGLE exact
comparison parent. For an ordinary letter they are zero and unused. -/
theorem app_at_exact_parent {P : ℕ → Prop} (L : Laws P)
    {i a s : ℕ} {y : ℕ × ℕ × ℕ × ℕ} (valid : 1 ≤ i ∧ i ≤ 8)
    (h : (letter i).app a s = some y) (t : ℕ)
    (gate : (i = 5 ∨ i = 6) → Q P (y.2.2.1+y.2.2.2*t)) :
    P (a+s*t) ↔ P (y.1+y.2.1*t) := by
  unfold Lw.app at h
  split at h
  · exact absurd h (by simp)
  · rename_i z hz
    have eqn := Option.some.inj h
    subst eqn
    apply aff_sound hz t
    obtain ⟨lower,upper⟩ := valid
    interval_cases i <;>
      simp only [letter,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
        Nat.one_mul,Nat.mul_one] at *
    · exact L.even _
    · exact (L.even _).symm
    · exact L.odd _
    · exact (L.odd _).symm
    · have g := gate (by simp)
      have pe : 10+144*(a/144)+144*(s/144)*t = 
          144*(a/144+s/144*t)+10 := by ring
      change P (10+144*(a/144)+144*(s/144)*t) ↔
        P (9*(10+144*(a/144)+144*(s/144)*t)-1) at g
      rw [pe] at g
      have ue : 9*(144*(a/144+s/144*t)+10)-1 = 
          1296*(a/144+s/144*t)+89 := by omega
      change P (144*(a/144+s/144*t)+10) ↔
        P (9*(144*(a/144+s/144*t)+10)-1) at g
      rw [ue] at g
      exact g
    · have g := gate (by simp)
      have pe : 10+144*(a/1296)+144*(s/1296)*t = 
          144*(a/1296+s/1296*t)+10 := by ring
      change P (10+144*(a/1296)+144*(s/1296)*t) ↔
        P (9*(10+144*(a/1296)+144*(s/1296)*t)-1) at g
      rw [pe] at g
      have ue : 9*(144*(a/1296+s/1296*t)+10)-1 = 
          1296*(a/1296+s/1296*t)+89 := by omega
      change P (144*(a/1296+s/1296*t)+10) ↔
        P (9*(144*(a/1296+s/1296*t)+10)-1) at g
      rw [ue] at g
      exact g.symm
    · exact L.four _
    · exact (L.four _).symm

/-- The cursor advances exactly when G/R purchases one listed request. -/
def primitive (R : Array Request) (srcA srcS i a s cursor : ℕ) : Option State :=
  if 1 ≤ i ∧ i ≤ 8 then
    match (letter i).app a s with
    | none => none
    | some y =>
      if i = 5 ∨ i = 6 then
        if R[cursor]? = some ⟨srcA,srcS,y.2.2.1,y.2.2.2⟩ then
          some (y.1,y.2.1,cursor+1)
        else none
      else some (y.1,y.2.1,cursor)
  else none

theorem primitive_sound {P : ℕ → Prop} (L : Laws P)
    {R : Array Request} {srcA srcS i a s cursor : ℕ} {out : State}
    (checked : primitive R srcA srcS i a s cursor = some out) (t : ℕ)
    (calls : Calls P R (srcA+srcS*t)) :
    P (a+s*t) ↔ P (out.1+out.2.1*t) := by
  unfold primitive at checked
  split at checked
  · rename_i valid
    split at checked
    · exact absurd checked (by simp)
    · rename_i y hy
      split at checked
      · rename_i isGate
        split at checked
        · rename_i lookup
          have eqn := Option.some.inj checked
          subst eqn
          apply app_at_exact_parent L valid hy t
          intro _
          exact calls _ (request_mem_of_lookup lookup) t rfl
        · exact absurd checked (by simp)
      · rename_i ordinary
        have eqn := Option.some.inj checked
        subst eqn
        apply app_at_exact_parent L valid hy t
        intro isGate
        exact False.elim (ordinary isGate)
  · exact absurd checked (by simp)

#print axioms app_at_exact_parent
#print axioms primitive_sound
end CollatzConjecture.OneFamilySparseSourceChecker


/-! Source-aware replay of the accepted one-family grammar and word stream.
The old grammar is expanded only to its primitive affine laws. Every G/R
consumes one checked entry of the original request array at the supplied
cursor. Array positions and packed grammar data are untrusted inputs.
-/
namespace CollatzConjecture.OneFamilySparseSourceChecker
open OneFamilyReduction
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Expand an old straight-line grammar symbol, preserving the exact
request-array cursor. Fuel bounds expansion even for malformed grammars. -/
def symbol (g : ℕ) (R : Array Request) (srcA srcS : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Option State
  | 0, _, _, _, _ => none
  | f+1, i, a, s, cursor =>
    if i < 9 then primitive R srcA srcS i a s cursor
    else
      match symbol g R srcA srcS f (ruleL g i) a s cursor with
      | none => none
      | some mid => symbol g R srcA srcS f (ruleR g i) mid.1 mid.2.1 mid.2.2

theorem symbol_sound {P : ℕ → Prop} (L : Laws P)
    {g : ℕ} {R : Array Request} {srcA srcS : ℕ} :
    ∀ (f i a s cursor : ℕ) (out : State),
      symbol g R srcA srcS f i a s cursor = some out →
      ∀ t, Calls P R (srcA+srcS*t) →
        (P (a+s*t) ↔ P (out.1+out.2.1*t))
  | 0, _, _, _, _, _, checked => by simp [symbol] at checked
  | f+1, i, a, s, cursor, out, checked => by
    intro t calls
    simp only [symbol] at checked
    split at checked
    · exact primitive_sound L checked t calls
    · split at checked
      · exact absurd checked (by simp)
      · rename_i mid hm
        have lo := symbol_sound L f (ruleL g i) a s cursor mid hm t calls
        have up := symbol_sound L f (ruleR g i) mid.1 mid.2.1 mid.2.2 out checked t calls
        exact lo.trans up

/-- Run the same 10-bit, zero-terminated compressed words as the accepted
Core. The returned tuple is (endpointBase,endpointStride,nextRequestCursor).
The separate symbol fuel is a grammar-depth bound, not a mathematical
assumption about the source. -/
def word (g : ℕ) (R : Array Request) (srcA srcS symbolFuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Option State
  | 0, _, _, _, _ => none
  | f+1, w, a, s, cursor =>
    if w%1024 = 0 then some (a,s,cursor)
    else
      match symbol g R srcA srcS symbolFuel (w%1024) a s cursor with
      | none => none
      | some mid => word g R srcA srcS symbolFuel f (w/1024) mid.1 mid.2.1 mid.2.2

theorem word_sound {P : ℕ → Prop} (L : Laws P)
    {g : ℕ} {R : Array Request} {srcA srcS symbolFuel : ℕ} :
    ∀ (f w a s cursor : ℕ) (out : State),
      word g R srcA srcS symbolFuel f w a s cursor = some out →
      ∀ t, Calls P R (srcA+srcS*t) →
        (P (a+s*t) ↔ P (out.1+out.2.1*t))
  | 0, _, _, _, _, _, checked => by simp [word] at checked
  | f+1, w, a, s, cursor, out, checked => by
    intro t calls
    simp only [word] at checked
    split at checked
    · have eqn := Option.some.inj checked
      subst eqn
      exact Iff.rfl
    · split at checked
      · exact absurd checked (by simp)
      · rename_i mid hm
        have lo := symbol_sound L symbolFuel (w%1024) a s cursor mid hm t calls
        have up := word_sound L f (w/1024) mid.1 mid.2.1 mid.2.2 out checked t calls
        exact lo.trans up

#print axioms symbol_sound
#print axioms word_sound
end CollatzConjecture.OneFamilySparseSourceChecker


/-! A state-threading checker for the accepted residue-tree format.
The leaf checker is a parameter: all payloads and addresses are untrusted.
This module proves only the generic tree composition rule, with no numeric
certificate and no assumption about the content of its payload.
-/
namespace CollatzConjecture.OneFamilySparseTreeWalk

open OneFamilyReduction

def walk {State : Type} (leaf : Nat → Nat → Nat → State → Option State)
    (ts : List Nat) : Nat → Nat → Nat → Nat → State → Option (Nat × State)
  | 0, _, _, _, _ => none
  | f+1, st, r, h, state =>
    if st%4=2 then
      match walk leaf ts f (st/4) r (2*h) state with
      | none => none
      | some first => walk leaf ts f first.1 (r+h) (2*h) first.2
    else if st%4=3 then
      match walk leaf ts f (st/4) r (3*h) state with
      | none => none
      | some first =>
        match walk leaf ts f first.1 (r+h) (3*h) first.2 with
        | none => none
        | some second => walk leaf ts f second.1 (r+2*h) (3*h) second.2
    else if st%4=1 then
      match walk leaf ts f
        (nth ts (st/4%262144/8192) >>> (st/4%262144%8192)) r h state with
      | none => none
      | some result => some (st/1048576,result.2)
    else
      match leaf (st/4%32768) r h state with
      | none => none
      | some result => some (st/131072,result)

theorem walk_sound {State : Type}
    (leaf : Nat → Nat → Nat → State → Option State) (ts : List Nat)
    (R : Nat → Nat → Prop)
    (two : ∀ r h, R r (2*h) → R (r+h) (2*h) → R r h)
    (three : ∀ r h, R r (3*h) → R (r+h) (3*h) → R (r+2*h) (3*h) → R r h)
    (leaf_sound : ∀ off r h s s', leaf off r h s=some s' → R r h) :
    ∀ f st r h s result, walk leaf ts f st r h s=some result → R r h
  | 0, _, _, _, _, _, checked => by simp [walk] at checked
  | f+1, st, r, h, s, result, checked => by
    simp only [walk] at checked
    split_ifs at checked with c2 c3 c1
    · split at checked
      · contradiction
      · rename_i first first_ok
        exact two r h
          (walk_sound leaf ts R two three leaf_sound f _ r _ s first first_ok)
          (walk_sound leaf ts R two three leaf_sound f first.1 _ _ first.2 result checked)
    · split at checked
      · contradiction
      · rename_i first first_ok
        split at checked
        · contradiction
        · rename_i second second_ok
          exact three r h
            (walk_sound leaf ts R two three leaf_sound f _ r _ s first first_ok)
            (walk_sound leaf ts R two three leaf_sound f first.1 _ _ first.2 second second_ok)
            (walk_sound leaf ts R two three leaf_sound f second.1 _ _ second.2 result checked)
    · split at checked
      · contradiction
      · rename_i target target_ok
        exact walk_sound leaf ts R two three leaf_sound f _ r h s target target_ok
    · split at checked
      · contradiction
      · rename_i final final_ok
        exact leaf_sound _ r h s final final_ok

#print axioms walk_sound
end CollatzConjecture.OneFamilySparseTreeWalk


/-! Source-aware rows, zero-cofactor repair and residue-tree composition.
The offsets, words, grammar, request array and tree are arbitrary inputs.
-/
namespace CollatzConjecture.OneFamilySparseSourceTree
open OneFamilyReduction OneFamilySparseSourceChecker

def AtRow (P : Nat → Prop) (R : Array Request) (r h : Nat) : Prop :=
  ∀ j, Calls P R (4*(r+h*j)+3) → Smaller P (4*(r+h*j)+3)

def leaf (g : Nat) (R : Array Request) (ws : List Nat)
    (off r h offsets : Nat) : Option Nat :=
  if OneFamilySparseBaseStandalone.baseOK r=true then
    match OneFamilySparseSourceChecker.word g R (4*(r+h)+3) (4*h) 64 64
        ((nth ws (off/2048) >>> (10*(off%2048)))%2^280)
        (4*(r+h)+3) (4*h) (offsets%32768) with
    | none => none
    | some y =>
      if 0<y.1 ∧ y.1<4*(r+h)+3 ∧ y.2.1≤4*h then some (offsets/32768)
      else none
  else none

theorem leaf_sound {P : Nat → Prop} (L : Laws P)
    (g : Nat) (R : Array Request) (ws : List Nat)
    (off r h offsets result : Nat)
    (checked : leaf g R ws off r h offsets=some result) : AtRow P R r h := by
  unfold leaf at checked
  split at checked
  · rename_i base_checked
    split at checked
    · contradiction
    · rename_i y word_checked
      split at checked
      · rename_i bounds
        intro j calls
        cases j with
        | zero =>
          simpa only [Smaller,Nat.mul_zero,Nat.add_zero] using
            OneFamilySparseBaseStandalone.baseOK_sound L base_checked
        | succ t =>
          have source_eq : 4*(r+h*(t+1))+3=(4*(r+h)+3)+(4*h)*t := by ring
          have source_calls : Calls P R ((4*(r+h)+3)+(4*h)*t) := by
            rw [←source_eq]
            exact calls
          have label := OneFamilySparseSourceChecker.word_sound L 64 _ _ _ _ y word_checked t source_calls
          have slope := Nat.mul_le_mul_right t bounds.2.2
          refine ⟨y.1+y.2.1*t,by omega,?_,?_⟩
          · rw [source_eq]
            omega
          · rw [source_eq]
            exact label
      · contradiction
  · contradiction

theorem splitTwo {P : Nat → Prop} {R : Array Request} {r h : Nat}
    (a : AtRow P R r (2*h)) (b : AtRow P R (r+h) (2*h)) : AtRow P R r h := by
  intro j
  obtain ⟨i,hi|hi⟩ : ∃ i, j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
  · have result := a i
    rwa [show r+2*h*i=r+h*j by rw [hi]; ring] at result
  · have result := b i
    rwa [show r+h+2*h*i=r+h*j by rw [hi]; ring] at result

theorem splitThree {P : Nat → Prop} {R : Array Request} {r h : Nat}
    (a : AtRow P R r (3*h)) (b : AtRow P R (r+h) (3*h))
    (c : AtRow P R (r+2*h) (3*h)) : AtRow P R r h := by
  intro j
  obtain ⟨i,hi|hi|hi⟩ : ∃ i, j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := ⟨j/3,by omega⟩
  · have result := a i
    rwa [show r+3*h*i=r+h*j by rw [hi]; ring] at result
  · have result := b i
    rwa [show r+h+3*h*i=r+h*j by rw [hi]; ring] at result
  · have result := c i
    rwa [show r+2*h+3*h*i=r+h*j by rw [hi]; ring] at result

theorem checked_row {P : Nat → Prop} (L : Laws P)
    {g : Nat} {R : Array Request} {ws ts : List Nat}
    {f st r h offsets : Nat} {result : Nat × Nat}
    (checked : OneFamilySparseTreeWalk.walk (leaf g R ws) ts
      f st r h offsets=some result) : AtRow P R r h :=
  OneFamilySparseTreeWalk.walk_sound (leaf g R ws) ts (AtRow P R)
    (fun _ _ => splitTwo) (fun _ _ => splitThree) (leaf_sound L g R ws)
    f st r h offsets result checked

def SourceRule (R : Array Request) : Prop :=
  ∀ P : Nat → Prop, Laws P → ∀ n, 1<n → Calls P R n → Smaller P n

theorem sourceRule_of_root {R : Array Request}
    (root : ∀ P : Nat → Prop, Laws P → AtRow P R 0 1) : SourceRule R := by
  intro P L n positive calls
  by_cases even : n%2=0
  · have coordinate : n=2*(n/2) := by omega
    refine ⟨n/2,by omega,by omega,?_⟩
    calc
      P n ↔ P (2*(n/2)) := by rw [←coordinate]
      _ ↔ P (n/2) := L.even _
  · have residue : n=4*(n/4)+1 ∨ n=4*(n/4)+3 := by omega
    rcases residue with first|third
    · have odd_coordinate : n=2*(2*(n/4))+1 := by omega
      have out_coordinate : 3*(2*(n/4))+2=2*(3*(n/4)+1) := by ring
      refine ⟨3*(n/4)+1,by omega,by omega,?_⟩
      calc
        P n ↔ P (2*(2*(n/4))+1) := by rw [←odd_coordinate]
        _ ↔ P (3*(2*(n/4))+2) := L.odd _
        _ ↔ P (2*(3*(n/4)+1)) := by rw [out_coordinate]
        _ ↔ P (3*(n/4)+1) := L.even _
    · have row := root P L (n/4)
      rw [show 4*(0+1*(n/4))+3=n by omega] at row
      exact row calls

#print axioms leaf_sound
#print axioms checked_row
#print axioms sourceRule_of_root
end CollatzConjecture.OneFamilySparseSourceTree
