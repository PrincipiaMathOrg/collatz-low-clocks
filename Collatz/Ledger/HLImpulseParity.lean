import Collatz.Ledger.HLImpulseRoot

/-!
# Reading the boundary of a repeated word from its gap parities
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two)
open HLPriority HLScopeFilter HLResidue HLRestartDyadic
open HLGridBound HLBlockRestart HLRestartAffine

variable {w v e f p c x : Seq} {n i j k a r t : ℕ} {z : F}

def Match (e : Seq) (i j : ℕ) := ∀ k, e (i+k)%2=e (j+k)%2

theorem Train.first (h : Train w n e c p) (pos : 0<n) (eq : w 0=2) (i : ℕ) :
    e (c i)=2 := by
  have q := h.read i 0 (by omega)
  rwa [Nat.add_zero,ite_eq_left pos,eq] at q

theorem Train.quiet (h : Train w n e c p) (l : c i+n ≤ k) (u : k < c (i+1)) :
    e k=1 := by
  rw [h.len] at u
  have q := h.read i (k-c i) (by omega)
  rwa [Nat.add_sub_of_le (by omega),ite_eq_right (by omega)] at q

theorem Train.pause_le (h : Train w n e c p) (pos : 0<n) (eq : w 0=2)
    (s : Match e (c i) (c j)) : p j ≤ p i := by
  by_contra! t
  have q := s (n+p i)
  rw [← h.len,h.first pos eq,h.read j (n+p i) (by omega),ite_eq_right (by omega)] at q
  omega

theorem Train.sync (h : Train w n e c p) (pos : 0<n) (eq : w 0=2)
    (s : Match e (c i) (c j)) :
    ∀ k, e (c i+k)=e (c j+k) := by
  intro k
  induction k using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    have a := h.pause_le pos eq s
    have b := h.pause_le pos eq (i:=j) (j:=i) (fun t => (s t).symm)
    have q : p i=p j := by omega
    by_cases l : k<n+p i
    · rw [h.read i k l,h.read j k (by omega)]
    have m : Match e (c (i+1)) (c (j+1)) := by
      intro t
      rw [h.len,h.len,q,Nat.add_assoc (c i),Nat.add_assoc (c j),s]
    have u := ih (k-(n+p i)) (by omega) m
    rw [h.len,h.len,←q,Nat.add_assoc,Nat.add_assoc (c j),Nat.add_sub_of_le (by omega)] at u
    exact u

theorem Train.color (h : Train w n e c p) (pos : 0<n) (eq : w 0=2)
    (wide : ∀ i, n ≤ p i) (u : Free e) : Good 0 e := by
  intro i j a
  have s : Match e i j := a
  obtain ⟨k,l,b⟩ := h.toLayout.locate (j+(c (i+1)-i))
  have r := h.len i
  have d : i ≤ c i := h.inc.id_le i
  have t := wide i
  have q := s (c (i+1)-i)
  rw [Nat.add_sub_of_le (by omega),h.first pos eq] at q
  have m : c k=j+(c (i+1)-i) := by
    by_contra no
    have y : j+(c (i+1)-i)<c k+n := by
      by_contra! wrong
      rw [h.quiet wrong b] at q
      omega
    have w₁ := s (c k-j)
    rw [h.quiet (i:=i) (k:=i+(c k-j)) (by omega) (by omega),Nat.add_sub_of_le (by omega),
      h.first pos eq] at w₁
    omega
  have ma : Match e (c (i+1)) (c k) := by
    intro y
    have b₁ := s (c (i+1)-i+y)
    rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_sub_of_le (by omega),←m] at b₁
    exact b₁
  have c₀ := u (c (i+1)) (c k) (h.sync pos eq ma)
  omega

#print axioms Train.pause_le
#print axioms Train.sync
#print axioms Train.color

theorem Train.emit (h : Train w n e c p) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : Cut (center a (2^r*3^t)) w v n) (hp : 0<a)
    (pv : ∀ i<n, 0 < v i) (pos : 0<n) (eq : v 0=2) (wide : ∀ i, n ≤ p i)
    (nz : z ≠ 0) (s : ‖z‖<1) (root : mass z v 0 n=0) : Available (gate z).holds := by
  obtain ⟨f,g⟩ := h.toLayout.insert v
  obtain ⟨i,y,hy,esc⟩ := h.visitor hx u g q hp pv
  have free : Free f := Free.unshift i (fun _ _ => HLScopeLift.distinct hy esc)
  have parity := g.color pos eq wide free
  refine ⟨y,drop f i,hy,esc,(fieldTest (2*z)).tail (g.light root nz s) i,?_⟩
  exact Free.tail parity i

#print axioms Train.emit

open HLRestartMove (tile)

/-- Start r steps before the second core. This changes where the
pauses are split but not the actual ray. -/
theorem Train.borrow (h : Train (tile w 1 0) (1+n) e c p)
    (wide : ∀ i, r+k ≤ p i) :
    ∃ b c' p', Train (tile w (r+1) r) (r+1+n) (drop e b) c' p' ∧
      ∀ i, k ≤ p' i := by
  let b := c 1-r
  let s (i : ℕ) := c (i+1)-c 1
  let q (i : ℕ) := p (i+1)-r
  have up (i : ℕ) : b+s i+r=c (i+1) := by
    have v : c 1=c 0+(1+n+p 0) := h.len 0
    have := wide 0
    have a : c 1 ≤ c (i+1) := h.inc.monotone (by omega)
    unfold b s
    omega
  have len (i : ℕ) : s (i+1)=s i+(r+1+n+q i) := by
    have := h.len (i+1)
    have := up i
    have := up (i+1)
    have := wide (i+1)
    unfold q
    omega
  refine ⟨b,s,q,⟨⟨by simp [s],strictMono_nat_of_lt_succ (by intro i; rw [len]; omega),len⟩,
    ?_⟩,by intro i; have := wide (i+1); unfold q; omega⟩
  intro i j l
  have t := up i
  have a := wide i
  have v := h.len i
  change e (b+(s i+j))=_
  by_cases lt : j<r
  · rw [h.quiet (i:=i) (by omega) (by omega),ite_eq_left (by omega),tile,
      ite_eq_left (by omega),ite_eq_right (by omega)]
  have eq := h.read (i+1) (j-r) (by unfold q at l; omega)
  rw [show b+(s i+j)=c (i+1)+(j-r) by omega,eq]
  by_cases u : j<r+1+n
  · rw [ite_eq_left (by omega),ite_eq_left u,tile,tile]
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right (by omega),ite_eq_right u]

#print axioms Train.borrow

end CollatzConjecture.HLImpulse
