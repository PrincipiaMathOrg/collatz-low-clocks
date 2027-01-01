import Collatz.Community.Ledger.Row314WitnessBlocks
import Collatz.Community.Ledger.WalletUnifiedResidual

/-! # Descent to a smaller positive label using a prescribed set of bottom profiles

The data are binary and ternary subdivisions with short lists of deductions.
There are no truncations of the natural parameter. The only non-ordinary
rules on labels are the two forks in Laws, discharged from invariance separately.
-/
namespace CollatzConjecture.WalletIntervalChecker
open Function
open Row314WitnessBlocks (fast_iter fast_iter_eq)
open WalletFiveEqualRank (Q)
open TriplingNineStackedThree (Bottom)

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

abbrev Label := ℕ × ℕ

def value (v : Label) (t : ℕ) := v.1 + v.2*t
def stride (i j : ℕ) := 2^i * 3^j
def norm (a i j : ℕ) : Label := fast_iter i 0 a (3^j)
def liftBy (v : Label) (d r : ℕ) : Label := (d*v.1+r,d*v.2)

structure Laws (P : ℕ → Prop) : Prop where
  inv : ∀ n, P n ↔ P (shortcutStep n)
  fork : ∀ x d, d=1 ∨ d=2 → (P x ↔ P (9*x+4*d)) → (P x ↔ P (3*x+d))

variable {P : ℕ → Prop} {a b x i j t m R : ℕ}

theorem walk (L : Laws P) (d n : ℕ) : P n ↔ P (shortcutStep^[d] n) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (L.inv _)

theorem normal (L : Laws P) (a i j t : ℕ) :
    P (a+stride i j*t) ↔ P (value (norm a i j) t) := by
  have e := Ray40Witness.iter_spec i 0 a (3^j) t
  simp only [Nat.zero_mod,Nat.zero_add] at e
  have init : a+stride i j*t = a+3^j*(2^i*t) := by unfold stride;ring
  unfold norm value
  rw [fast_iter_eq,←e,init]
  exact walk L i _

theorem lifted (v : Label) (d r t : ℕ) :
    value (liftBy v d r) t = d*value v t + r := by
  simp only [value,liftBy]
  ring

/-- The low bits of m select 224, 303 and 314. Mode 8 uses only 532 mod 576. -/
def Member (m x : ℕ) :=
  (m%2=1 ∧ x%288=244) ∨ (m/2%2=1 ∧ x%144=91) ∨ (m/4%2=1 ∧ x%288=82) ∨
    (m=8 ∧ x%576=532)

def Uniform (m x s : ℕ) :=
  (m%2=1 ∧ x%288=244 ∧ s%288=0) ∨ (m/2%2=1 ∧ x%144=91 ∧ s%144=0) ∨
    (m/4%2=1 ∧ x%288=82 ∧ s%288=0) ∨ (m=8 ∧ x%576=532 ∧ s%576=0)

instance (m x s : ℕ) : Decidable (Uniform m x s) := by unfold Uniform;infer_instance

theorem member_bottom (h : Member m x) : Bottom x := by
  rcases h with h|h|h|h
  · exact .inl h.2
  · exact .inr (.inl h.2)
  · exact .inr (.inr h.2)
  · exact .inl (by have := h.2;omega)

theorem eight (x : ℕ) : Member 8 x ↔ x%576=532 := by
  unfold Member
  omega

theorem stable {s : ℕ} (h : Uniform m x s) (t : ℕ) : Member m (x+s*t) := by
  have rule (d r : ℕ) (hd : x%d=r) (hs : s%d=0) : (x+s*t)%d=r := by
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hs
    rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left,hd]
  rcases h with ⟨v,r,u⟩|⟨v,r,u⟩|⟨v,r,u⟩|⟨v,r,u⟩
  · exact Or.inl ⟨v,rule _ _ r u⟩
  · exact Or.inr (Or.inl ⟨v,rule _ _ r u⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨v,rule _ _ r u⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨v,rule _ _ r u⟩))

def Fund (m n : ℕ) (P : ℕ → Prop) := ∀ c, 0<c → Member m c → c<n → Q P c

def Short (a b x s : ℕ) := 0<x ∧ x<a ∧ s≤b
instance (a b x s : ℕ) : Decidable (Short a b x s) := by unfold Short;infer_instance

theorem shorter {s : ℕ} (h : Short a b x s) (t : ℕ) :
    0 < x+s*t ∧ x+s*t < a+b*t :=
  ⟨by have := h.1; omega, Nat.add_lt_add_of_lt_of_le h.2.1 (Nat.mul_le_mul_right _ h.2.2)⟩

def Ready (m R a b x i j : ℕ) :=
  Short (R*a) (R*b) x (stride i j) ∧ Uniform m x (stride i j)

instance (m R a b x i j : ℕ) : Decidable (Ready m R a b x i j) := by
  unfold Ready; infer_instance

def high (x i j : ℕ) := norm (9*x-1) i (j+2)

theorem gate (L : Laws P) (fund : Fund m (R*(a+b*t)) P) (ok : Ready m R a b x i j) :
    P (value (norm x i j) t) ↔ P (value (high x i j) t) := by
  obtain ⟨pos,lt⟩ := shorter ok.1 t
  rw [show R*a+R*b*t=R*(a+b*t) by ring] at lt
  have q := fund _ pos (stable ok.2 t) lt
  have p := ok.1.1
  have s : stride i (j+2) = 9*stride i j := by unfold stride; rw [pow_add]; ring
  have h := normal L (9*x-1) i (j+2) t
  rw [show 9*x-1+stride i (j+2)*t=9*(x+stride i j*t)-1 by rw [s,Nat.mul_assoc];omega] at h
  exact (normal L x i j t).symm.trans (q.trans h)

/-- Codes put the operation in two low bits, then i and j in six bits each.
    The remaining bits are the helper constant or the lower fork label. -/
def constOf (u : ℕ) := u/16384
def bins (u : ℕ) := u/4%64
def trits (u : ℕ) := u/256%64
def lo (u : ℕ) := norm (constOf u) (bins u) (trits u)
def hi (u : ℕ) := high (constOf u) (bins u) (trits u)
def first (u : ℕ) := if u%4=0 then lo u else hi u
def last (u : ℕ) := if u%4=0 then hi u else lo u
def base (u : ℕ) : Label := (constOf u, 3^trits u)
def shiftOf (u : ℕ) := u%2+1

def can (m R a b u : ℕ) (xs : List Label) : Bool :=
  if u%4 < 2 then decide (Ready m R a b (constOf u) (bins u) (trits u) ∧ first u ∈ xs)
  else decide (base u ∈ xs ∧ liftBy (base u) 9 (4*shiftOf u) ∈ xs)

def result (u : ℕ) :=
  if u%4 < 2 then last u else liftBy (base u) 3 (shiftOf u)

def Known (P : ℕ → Prop) (t n : ℕ) (xs : List Label) :=
  ∀ v ∈ xs, P n ↔ P (value v t)

theorem advance (L : Laws P) (fund : Fund m (R*(a+b*t)) P)
    {n u : ℕ} {xs : List Label} (known : Known P t n xs)
    (ok : can m R a b u xs = true) : P n ↔ P (value (result u) t) := by
  unfold can at ok
  unfold result
  by_cases gg : u%4 < 2
  · rw [if_pos gg] at ok ⊢
    obtain ⟨good,inList⟩ := of_decide_eq_true ok
    have q : P (value (lo u) t) ↔ P (value (hi u) t) := gate L fund good
    refine (known _ inList).trans ?_
    unfold first last
    by_cases e : u%4=0
    · rw [if_pos e,if_pos e]
      exact q
    · rw [if_neg e,if_neg e]
      exact q.symm
  · rw [if_neg gg] at ok ⊢
    obtain ⟨low,up⟩ := of_decide_eq_true ok
    have a0 := known _ low
    have a1 := known _ up
    rw [lifted] at a1 ⊢
    exact a0.trans (L.fork (value (base u) t) (shiftOf u) (by unfold shiftOf;omega) (a0.symm.trans a1))

def trace (m R a b : ℕ) (y : Label) : List ℕ → List Label → Bool
  | [], xs => decide (y ∈ xs)
  | u::us, xs => can m R a b u xs && trace m R a b y us (result u::xs)

theorem trace_sound (L : Laws P) (fund : Fund m (R*(a+b*t)) P)
    {n : ℕ} {y : Label} (us : List ℕ) (xs : List Label)
    (known : Known P t n xs) (ok : trace m R a b y us xs = true) :
    P n ↔ P (value y t) := by
  induction us generalizing xs with
  | nil => exact known _ (of_decide_eq_true ok)
  | cons u us ih =>
    obtain ⟨good,more⟩ := Bool.and_eq_true_iff.mp ok
    refine ih _ ?_ more
    intro v hv
    rcases List.mem_cons.mp hv with rfl | tail
    · exact advance L fund known good
    · exact known v tail

def checkRow (m R a i j y k l : ℕ) (us : List ℕ) :=
  decide (Short a (stride i j) y (stride k l)) &&
  trace m R a (stride i j) (norm y k l) us [norm a i j]

def Descent (m R n : ℕ) :=
  ∀ {P : ℕ → Prop}, Laws P → Fund m (R*n) P → ∃ z, 0<z ∧ z<n ∧ (P n ↔ P z)

def Row (m R a i j : ℕ) :=
  ∀ t, Descent m R (a+stride i j*t)

theorem row_sound {y k l : ℕ} {us : List ℕ} (ok : checkRow m R a i j y k l us = true) :
    Row m R a i j := by
  intro t P L fund
  obtain ⟨sm,tr⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,lt⟩ := shorter (of_decide_eq_true sm) t
  refine ⟨_,pos,lt,?_⟩
  have start : Known P t (a+stride i j*t) [norm a i j] := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact normal L _ _ _ _
  exact (trace_sound L fund us _ start tr).trans (normal L y k l t).symm

theorem two (left : Row m R a (i+1) j)
    (right : Row m R (a+stride i j) (i+1) j) : Row m R a i j := by
  intro t
  obtain ⟨q,h|h⟩ : ∃ q, t=2*q ∨ t=2*q+1 := ⟨t/2,by omega⟩
  · rw [h,show a+stride i j*(2*q)=a+stride (i+1) j*q by unfold stride;rw [pow_succ];ring]
    exact left q
  · rw [h,show a+stride i j*(2*q+1)=a+stride i j+stride (i+1) j*q by
      unfold stride;rw [pow_succ];ring]
    exact right q

theorem three (l : Row m R a i (j+1))
    (mid : Row m R (a+stride i j) i (j+1))
    (r : Row m R (a+2*stride i j) i (j+1)) : Row m R a i j := by
  intro t
  obtain ⟨q,h|h|h⟩ : ∃ q, t=3*q ∨ t=3*q+1 ∨ t=3*q+2 := ⟨t/3,by omega⟩
  · rw [h,show a+stride i j*(3*q)=a+stride i (j+1)*q by unfold stride;rw [pow_succ];ring]
    exact l q
  · rw [h,show a+stride i j*(3*q+1)=a+stride i j+stride i (j+1)*q by
      unfold stride;rw [pow_succ];ring]
    exact mid q
  · rw [h,show a+stride i j*(3*q+2)=a+2*stride i j+stride i (j+1)*q by
      unfold stride;rw [pow_succ];ring]
    exact r q

inductive Tree where
  | leaf (y : ℕ) (ops : List ℕ)
  | pair (l r : Tree)
  | triple (l mid r : Tree)

def check (m R : ℕ) : Tree → ℕ → ℕ → ℕ → Bool
  | .leaf y ops, a, i, j => checkRow m R a i j (constOf y) (bins y) (trits y) ops
  | .pair l r, a, i, j => check m R l a (i+1) j &&
      check m R r (a+stride i j) (i+1) j
  | .triple l mid r, a, i, j => check m R l a i (j+1) &&
      (check m R mid (a+stride i j) i (j+1) &&
       check m R r (a+2*stride i j) i (j+1))

theorem sound (tree : Tree) (ok : check m R tree a i j = true) : Row m R a i j := by
  induction tree generalizing a i j with
  | leaf y ops =>
    rw [check] at ok
    exact row_sound ok
  | pair l r hl hr =>
    rw [check,Bool.and_eq_true_iff] at ok
    exact two (hl ok.1) (hr ok.2)
  | triple l mid r hl hm hr =>
    rw [check,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    exact three (hl ok.1) (hm ok.2.1) (hr ok.2.2)

/-- The budget includes no purchases at its upper endpoint. -/
theorem interval (cover : Row m R 3 2 0) (L : Laws P)
    {N : ℕ} (pay : Fund m (R*N) P) (n : ℕ) (pos : 0<n) (le : n≤N) :
    P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases eq : n=1
    · rw [eq]
    by_cases even : n%2=0
    · have step : shortcutStep n=n/2 := by
        simp [shortcutStep,Nat.even_iff,even]
      have h := L.inv n
      rw [step] at h
      exact h.trans (ih _ (by omega) (by omega) (by omega))
    by_cases one : n%4=1
    · have step : shortcutStep (shortcutStep n)=(3*n+1)/4 := by
        simp only [shortcutStep,Nat.even_iff]
        split_ifs <;> omega
      have h := (L.inv n).trans (L.inv _)
      rw [step] at h
      exact h.trans (ih _ (by omega) (by omega) (by omega))
    have d := cover (n/4) L
    rw [show 3+stride 2 0*(n/4)=n by rw [show stride 2 0=4 by decide];omega] at d
    obtain ⟨z,zp,lt,same⟩ := d fun c cp mem fee =>
      pay c cp mem (fee.trans_le (Nat.mul_le_mul_left R le))
    exact same.trans (ih z lt zp (lt.le.trans le))

-- One instance of each kind of fork from the 532-only certificate.
example : Row 8 32768 328347 13 5 :=
  sound (.leaf 3829910284 [156694030386045,38777310978,6528916849265]) (by decide +kernel)
example : Row 8 32768 111087 13 4 :=
  sound (.leaf 161974784 [786267703108,4373089539,26506670965369]) (by decide +kernel)

#print axioms eight
#print axioms walk
#print axioms normal
#print axioms lifted
#print axioms member_bottom
#print axioms stable
#print axioms shorter
#print axioms gate
#print axioms advance
#print axioms trace_sound
#print axioms row_sound
#print axioms two
#print axioms three
#print axioms sound
#print axioms interval
end CollatzConjecture.WalletIntervalChecker
