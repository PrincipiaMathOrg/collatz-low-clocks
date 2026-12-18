import Mathlib

namespace PrincipiaOneFamily

structure Laws (P : Nat → Prop) : Prop where
  even : ∀ k, P (2 * k) ↔ P k
  odd : ∀ k, P (2 * k + 1) ↔ P (3 * k + 2)
  gate : ∀ k, P (144 * k + 10) ↔ P (1296 * k + 89)

inductive Move | H | D | O | I | G | R
  deriving DecidableEq, Repr

structure Ray where
  a : Nat
  s : Nat
  deriving DecidableEq, Repr

def val (x : Ray) (t : Nat) := x.a + x.s * t
def form (m d : Nat) (x : Ray) : Ray := ⟨m*x.a+d,m*x.s⟩
def extract (x : Ray) (m d : Nat) : Ray := ⟨(x.a-d)/m,x.s/m⟩

theorem val_form (m d : Nat) (x : Ray) (t : Nat) :
    val (form m d x) t = m * val x t + d := by
  simp only [form, val]
  ring

def source : Move → Nat × Nat
  | .H => (2,0) | .D => (1,0) | .O => (2,1)
  | .I => (3,2) | .G => (144,10) | .R => (1296,89)
def dest : Move → Nat × Nat
  | .H => (1,0) | .D => (2,0) | .O => (3,2)
  | .I => (2,1) | .G => (1296,89) | .R => (144,10)

theorem moveLaw {P : Nat → Prop} (L : Laws P) (op : Move) (k : Nat) :
    P ((source op).1*k+(source op).2) ↔ P ((dest op).1*k+(dest op).2) := by
  cases op with
  | H => simpa [source,dest] using L.even k
  | D => simpa [source,dest] using (L.even k).symm
  | O => simpa [source,dest] using L.odd k
  | I => simpa [source,dest] using (L.odd k).symm
  | G => simpa [source,dest] using L.gate k
  | R => simpa [source,dest] using (L.gate k).symm

def stepRay (op : Move) (x : Ray) : Option Ray :=
  let u := extract x (source op).1 (source op).2
  if x = form (source op).1 (source op).2 u then
    some (form (dest op).1 (dest op).2 u)
  else none

theorem stepSound {P : Nat → Prop} (L : Laws P) {op : Move} {x y : Ray}
    (ok : stepRay op x = some y) (t : Nat) : P (val x t) ↔ P (val y t) := by
  let u := extract x (source op).1 (source op).2
  change (if x = form (source op).1 (source op).2 u then
    some (form (dest op).1 (dest op).2 u) else none) = some y at ok
  split at ok
  next h =>
    have hy := Option.some.inj ok
    have hleft := (congrArg (fun z => val z t) h).trans (val_form _ _ u t)
    have hright := (congrArg (fun z => val z t) hy.symm).trans (val_form _ _ u t)
    rw [hleft, hright]
    exact moveLaw L op (val u t)
  next => cases ok

def walk : List Move → Ray → Option Ray
  | [], x => some x
  | op :: rest, x => (stepRay op x).bind (walk rest)

theorem walkSound {P : Nat → Prop} (L : Laws P) (w : List Move)
    {x y : Ray} (ok : walk w x = some y) (t : Nat) : P (val x t) ↔ P (val y t) := by
  induction w generalizing x with
  | nil =>
    have h : x=y := Option.some.inj (by simpa [walk] using ok)
    rw [h]
  | cons op rest ih =>
    cases hx : stepRay op x with
    | none => simp [walk,hx] at ok
    | some z =>
      have hz : walk rest z = some y := by simpa [walk,hx] using ok
      apply (stepSound L hx t).trans
      apply ih
      exact hz

def Smaller (P : Nat → Prop) (n : Nat) := ∃ m, 0 < m ∧ m < n ∧ (P n ↔ P m)
def AtRow (P : Nat → Prop) (r h : Nat) := ∀ j, Smaller P (4*(r+h*j)+3)

theorem descentRay {P : Nat → Prop} (L : Laws P) (w : List Move) (x y : Ray)
    (ok : walk w x = some y) (order : 0<y.a ∧ y.a<x.a ∧ y.s≤x.s)
    (t : Nat) : Smaller P (val x t) := by
  obtain ⟨positive,strict,slope⟩ := order
  have hs : y.s*t ≤ x.s*t := Nat.mul_le_mul_right t slope
  refine ⟨val y t, ?_, ?_, walkSound L w ok t⟩ <;> unfold val <;> omega

theorem makeRow {P : Nat → Prop} (L : Laws P) (r h : Nat)
    (base tail : List Move) (b y : Ray)
    (hb : walk base ⟨4*r+3,0⟩ = some b)
    (ob : 0<b.a ∧ b.a<4*r+3 ∧ b.s≤0)
    (ht : walk tail ⟨4*(r+h)+3,4*h⟩ = some y)
    (ot : 0<y.a ∧ y.a<4*(r+h)+3 ∧ y.s≤4*h) : AtRow P r h := by
  intro j
  cases j with
  | zero =>
    simpa [val] using descentRay L base ⟨4*r+3,0⟩ b hb ob 0
  | succ t =>
    have he : 4*(r+h*Nat.succ t)+3 = val ⟨4*(r+h)+3,4*h⟩ t := by
      simp only [val,Nat.succ_eq_add_one]
      ring
    rw [he]
    exact descentRay L tail _ y ht ot t

theorem splitAt {P : Nat → Prop} {r h p : Nat} (hp : 0<p)
    (children : ∀ i, i<p → AtRow P (r+h*i) (h*p)) : AtRow P r h := by
  intro k
  have he : r+h*k = (r+h*(k%p))+(h*p)*(k/p) := by
    calc
      r+h*k = r+h*(k%p+p*(k/p)) := congrArg (fun z => r+h*z) (Nat.mod_add_div k p).symm
      _ = _ := by ring
  rw [he]
  exact children (k%p) (Nat.mod_lt _ hp) (k/p)

theorem splitTwo {P : Nat → Prop} {r h : Nat}
    (a : AtRow P r (h*2)) (b : AtRow P (r+h) (h*2)) : AtRow P r h := by
  apply splitAt (p:=2) (by decide)
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with hi0|hi1
  · subst i; simpa using a
  · subst i; simpa using b

theorem splitThree {P : Nat → Prop} {r h : Nat}
    (a : AtRow P r (h*3)) (b : AtRow P (r+h) (h*3))
    (c : AtRow P (r+h*2) (h*3)) : AtRow P r h := by
  apply splitAt (p:=3) (by decide)
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with hi0|hi1|hi2
  · subst i; simpa using a
  · subst i; simpa using b
  · subst i; simpa using c

theorem equalLaw {P : Nat → Prop} {x y : Nat} (h : x=y) : P x ↔ P y := by
  cases h
  rfl

theorem allOfRoot {P : Nat → Prop} (L : Laws P) (root : AtRow P 0 1) :
    ∀ n, 0<n → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos
    by_cases first : n=1
    · subst n; rfl
    have small : Smaller P n := by
      by_cases he : n%2=0
      · let k:=n/2
        have hnk : n=2*k := by dsimp [k]; omega
        refine ⟨k, ?_, ?_, ?_⟩
        · omega
        · omega
        · calc P n ↔ P (2*k) := equalLaw hnk
               _ ↔ P k := L.even k
      · let k:=n/4
        have hc : n=4*k+1 ∨ n=4*k+3 := by dsimp [k]; omega
        rcases hc with h1|h3
        · have hodd : n=2*(2*k)+1 := by omega
          have hend : 3*(2*k)+2=2*(3*k+1) := by omega
          refine ⟨3*k+1, by omega, by omega, ?_⟩
          calc P n ↔ P (2*(2*k)+1) := equalLaw hodd
               _ ↔ P (3*(2*k)+2) := L.odd (2*k)
               _ ↔ P (2*(3*k+1)) := equalLaw hend
               _ ↔ P (3*k+1) := L.even (3*k+1)
        · have ha : Smaller P (4*k+3) := by simpa using root k
          exact h3.symm ▸ ha
    obtain ⟨m,hm,hmn,heq⟩ := small
    exact heq.trans (ih m hmn hm)

end PrincipiaOneFamily
