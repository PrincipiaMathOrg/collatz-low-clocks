import Collatz.Ledger.HLScopeTwoRoot
import Collatz.Ledger.HLScopeDecoder
import Collatz.Ledger.HLRestartTouch

/-!
# Decoding arbitrary pauses using a finite 2-adic response

An expanding coefficient in the backward recurrence makes the
following state determine the label of the preceding block. Neither
the length of the pauses nor their number of different values is fixed.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two minus norm_left)
open HLScopeFilter HLPriority IsUltrametricDist

variable {V A B : ℕ → F} {z : F} {e x p c w : Seq} {i j n : ℕ}

/-- An arbitrary alphabet is allowed. Equal expansion norms must
identify the branch and its two affine coefficients. -/
theorem decode (fin : (Set.range V).Finite)
    (nz : 0 < ‖A 0‖) (eq : ∀ i, ‖A i‖=‖A 0‖)
    (big : ∀ i, 1 < ‖B i‖)
    (det : ∀ i j, ‖B i‖=‖B j‖ → A i=A j ∧ B i=B j ∧ p i=p j)
    (rule : ∀ i, V i=A i+B i*V (i+1)) :
    ∃ i j, i < j ∧ ∀ n, p (i+n)=p (j+n) := by
  obtain ⟨_,⟨k,rfl⟩,low⟩ := Set.exists_min_image _ (fun x => ‖x‖) fin
    (show (Set.range V).Nonempty from ⟨V 0,0,rfl⟩)
  have ratio (i : ℕ) : ‖B i‖*‖V (i+1)‖ ≤ max ‖V i‖ ‖A 0‖ := by
    rw [← norm_mul,show B i*V (i+1)=V i-A i by linear_combination -(rule i),← eq i]
    exact minus _ _
  have step (i : ℕ) (b : ‖V i‖ ≤ ‖A 0‖) : ‖V (i+1)‖ < ‖A 0‖ := by
    by_contra! m
    have q := ratio i
    rw [max_eq_right b] at q
    exact (not_lt_of_ge q) (m.trans_lt (lt_mul_of_one_lt_left (nz.trans_le m) (big i)))
  have init : ‖V k‖ < ‖A 0‖ := by
    by_contra! m
    have q := ratio k
    rw [max_eq_left m] at q
    have t : ‖V k‖ ≤ ‖V (k+1)‖ := low _ ⟨k+1,rfl⟩
    exact (not_lt_of_ge q) (t.trans_lt (lt_mul_of_one_lt_left (nz.trans_le (m.trans t)) (big _)))
  have small (n : ℕ) : ‖V (k+n)‖ < ‖A 0‖ := by
    induction n with
    | zero => exact init
    | succ n ih => exact step (k+n) ih.le
  have scale (i : ℕ) : ‖B (k+i)‖*‖V (k+i+1)‖=‖A 0‖ := by
    rw [←norm_mul,←eq (k+i),←norm_neg]
    apply norm_left
    rw [sub_neg_eq_add,←rule,eq]
    exact small i
  have prev (i j : ℕ) (u : V (k+(i+1))=V (k+(j+1))) :
      V (k+i)=V (k+j) ∧ p (k+i)=p (k+j) := by
    rw [← Nat.add_assoc,← Nat.add_assoc] at u
    have ni : ‖V (k+i+1)‖≠0 := by
      intro a
      have q := scale i
      rw [a,mul_zero] at q
      exact nz.ne q
    have d : ‖B (k+i)‖=‖B (k+j)‖ := by
      apply mul_right_cancel₀ ni
      rw [scale,u,scale]
    obtain ⟨a,b,r⟩ := det _ _ d
    exact ⟨by rw [rule (k+i),rule (k+j),a,b,u],r⟩
  have finite : (Set.range (fun i => V (k+i))).Finite := by
    apply fin.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨k+i,rfl⟩
  obtain ⟨i,j,l,u⟩ := HLScopeDecoder.before finite (fun i j v => (prev i j v).1)
  refine ⟨k+i,k+j,by omega,fun n => ?_⟩
  rw [Nat.add_assoc,Nat.add_assoc]
  exact (prev (i+n) (j+n) (by simpa only [Nat.add_assoc] using u (n+1))).2

theorem pauses {a b : F} (nz : a ≠ 0) (s : 1<‖z‖) (fin : (Set.range V).Finite)
    (big : ∀ i, 1 < ‖b*z^p i‖) (rule : ∀ i, V i=a+(b*z^p i)*V (i+1)) :
    ∃ i j, i < j ∧ ∀ n, p (i+n)=p (j+n) := by
  apply decode (A:=fun _ => a) (B:=fun i => b*z^p i) fin
    (norm_pos_iff.mpr nz) (fun _ => rfl) big _ rule
  intro i j h
  have l : ‖b‖ ≠ 0 := by
    intro t
    have v := big 0
    rw [norm_mul,t,zero_mul] at v
    norm_num at v
  simp only [norm_mul,norm_pow] at h
  have q := (pow_right_strictMono₀ s).injective (mul_left_cancel₀ l h)
  exact ⟨rfl,by rw [q],q⟩

#print axioms decode
#print axioms pauses

structure Layout (c p : Seq) (n : ℕ) : Prop where
  start : c 0 = 0
  inc : StrictMono c
  len : ∀ i, c (i+1) = c i + (n+p i)

/-- Fixed core of length n, then any number of unit symbols. -/
structure Train (w : Seq) (n : ℕ) (e c p : Seq) : Prop extends Layout c p n where
  read : ∀ i j, j<n+p i → e (c i+j)=if j<n then w j else 1

theorem Layout.locate (v : Layout c p n) (t : ℕ) : ∃ i, c i ≤ t ∧ t < c (i+1) := by
  induction t with
  | zero => exact ⟨0,v.start.le,by simpa [v.start] using v.inc (Nat.lt_succ_self 0)⟩
  | succ t ih =>
    obtain ⟨j,l,u⟩ := ih
    by_cases a : t+1<c (j+1)
    · exact ⟨j,by omega,a⟩
    exact ⟨j+1,by omega,lt_of_eq_of_lt (by omega : t+1=c (j+1)) (v.inc (Nat.lt_succ_self _))⟩

theorem Layout.spread (v : Layout c p n) {α : Type} (a : ℕ → α) :
    ∃ f : ℕ → α, ∀ i j, j<n+p i → f (c i+j)=a j := by
  classical
  choose loc l u using v.locate
  refine ⟨fun j => a (j-c (loc j)),fun i j m => ?_⟩
  have lo := l (c i+j)
  have hi := u (c i+j)
  have len := v.len i
  have eq : loc (c i+j)=i := by
    apply le_antisymm
    · by_contra! b
      have : c (i+1) ≤ c (loc (c i+j)) := v.inc.monotone b
      omega
    · by_contra! b
      have : c (loc (c i+j)+1) ≤ c i := v.inc.monotone b
      omega
  simp only [eq,Nat.add_sub_cancel_left]

theorem Layout.insert (v : Layout c p n) (w : Seq) : ∃ f, Train w n f c p := by
  obtain ⟨f,r⟩ := v.spread (fun j => if j<n then w j else 1)
  exact ⟨f,v,r⟩

theorem Train.extend (h : Train w n e c p) {α : Type} {f g : ℕ → α}
    (r : ∀ i j, j<n+p i → f (c i+j)=g j) (q : g 0=g (n+p i)) :
    ∀ j, j≤n+p i → f (c i+j)=g j := by
  intro j m
  rcases m.eq_or_lt with eq|l
  · rw [eq,←h.len]
    have a := h.inc (Nat.lt_succ_self (i+1))
    rw [h.len (i+1)] at a
    exact (r (i+1) 0 (by omega)).trans q
  exact r i j l

theorem Train.read_at (h : Train w n e c p) (t : ℕ) :
    e t=1 ∨ ∃ j<n, e t=w j := by
  obtain ⟨k,a,b⟩ := h.toLayout.locate t
  rw [h.len] at b
  have q := h.read k (t-c k) (by omega)
  rw [Nat.add_sub_of_le a] at q
  split_ifs at q with s
  · exact Or.inr ⟨_,s,q⟩
  exact Or.inl q

theorem Train.no_period (h : Train w n e c p) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (lt : i < j) (q : ∀ k, p (i+k)=p (j+k)) : False := by
  apply (h.inc lt).ne
  apply HLScopeLift.distinct hx u
  intro k
  induction k using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    have eq : p i = p j := q 0
    by_cases m : k<n+p i
    · rw [h.read i k m,h.read j k (by omega)]
    have a := h.inc (Nat.lt_succ_self i)
    rw [h.len] at a
    have z := ih (k-(n+p i)) (by omega) (Nat.add_lt_add_right lt 1)
      (fun l => by rw [Nat.add_assoc,Nat.add_assoc,q])
    rw [h.len,h.len,←eq,Nat.add_assoc,Nat.add_assoc (c j), Nat.add_sub_of_le (by omega)] at z
    exact z

#print axioms Layout.spread
#print axioms Layout.insert
#print axioms Train.no_period

end CollatzConjecture.HLImpulse
