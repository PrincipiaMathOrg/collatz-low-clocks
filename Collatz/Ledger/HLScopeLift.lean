import Collatz.Ledger.HLScopeLagScore
import Collatz.Ledger.SignedShortcutClock

/-!
# A bounded integer recurrence distinguishing packet families from their visitors

At successive odd visits let e be the gap. We separate sources admitting a bounded
integer solution to 2-eᵢ = cᵢ+cᵢ₊₁-cᵢ₊₂. No escaping H,L or H,K source admits one.
-/

namespace CollatzConjecture.HLScopeLift

open HLScopeFilter

def Lift (e : ℕ → ℕ) : Prop :=
  ∃ (c : ℕ → ℤ) (B : ℤ), (∀ i, -B ≤ c i ∧ c i ≤ B) ∧
    ∀ i, c i + c (i+1) + (e i : ℤ) = c (i+2) + 2

def HighLow (e : ℕ → ℕ) : Prop := ∀ i, e i ≤ 2 ∧ 3 ≤ e i + e (i+1)

def Packet (e : ℕ → ℕ) : Prop := ∀ i, e (2*i) + e (2*i+1) = 3

variable {x e : ℕ → ℕ}

theorem distinct (h : Marks x e) (hu : HasUnboundedOrbit (x 0)) {i j : ℕ}
    (eq : ∀ n, e (i+n) = e (j+n)) : i = j := by
  have all (k i j : ℕ) (hi : ∀ n, e (i+n) = e (j+n)) :
      x i ≡ x j [MOD 2^k] := by
    induction k generalizing i j with
    | zero => simp [Nat.ModEq,Nat.mod_one]
    | succ k ih =>
      have h0 : e i = e j := hi 0
      have m := ih (i+1) (j+1) (fun n => by
        rw [Nat.add_assoc,Nat.add_assoc,hi])
      have f : 3*x i+1 ≡ 3*x j+1 [MOD 2^(k+1)] := by
        rw [← h.step,← h.step,← h0]
        apply (m.mul_left' (2^e i)).of_dvd
        rw [← pow_add]
        exact pow_dvd_pow _ (by have := h.pos i; omega)
      exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow_left _)
        (Nat.ModEq.add_right_cancel' 1 f)
  have a := all (x i + x j) i j eq
  have b := Nat.lt_two_pow_self (n:=x i+x j)
  have same : x i = x j := by
    unfold Nat.ModEq at a
    rwa [Nat.mod_eq_of_lt (by omega : x i < 2^(x i+x j)),
      Nat.mod_eq_of_lt (by omega : x j < 2^(x i+x j))] at a
  apply h.inc.injective
  apply injective_shortcutIterates_of_hasUnboundedOrbit hu
  exact (h.hit i).trans (same.trans (h.hit j).symm)

private theorem repeat_pair {c : ℕ → ℤ} {B : ℤ}
    (bound : ∀ i, -B ≤ c i ∧ c i ≤ B) :
    ∃ i j : ℕ, i ≠ j ∧ c (2*i) = c (2*j) ∧ c (2*i+1) = c (2*j+1) := by
  let f : ℕ → Fin ((2*B).toNat+1) :=
    fun i => ⟨(c i+B).toNat,by have := bound i; omega⟩
  obtain ⟨i,j,n,q⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (f (2*k),f (2*k+1)))
  have a (i j : ℕ) (s : f i = f j) : c i = c j := by
    have v := congrArg Fin.val s
    dsimp [f] at v
    have := bound i
    have := bound j
    omega
  exact ⟨i,j,n,a _ _ (congrArg Prod.fst q),a _ _ (congrArg Prod.snd q)⟩

variable {c : ℕ → ℤ} {B : ℤ}
  (h : Marks x e) (hu : HasUnboundedOrbit (x 0))
  (bound : ∀ i, -B ≤ c i ∧ c i ≤ B)
  (recEq : ∀ i, c i + c (i+1) + (e i : ℤ) = c (i+2) + 2)

include h hu bound recEq in
private theorem highLow_first (g : HighLow e) (i j : ℕ)
    (a : c i = c j) (b : c (i+1) = c (j+1)) : ¬e i < e j := by
  intro lt
  let d (n : ℕ) := c (j+n) - c (i+n)
  have cap (n : ℕ) : d n ≤ 2*B := by
    dsimp [d]
    have := bound (j+n)
    have := bound (i+n)
    omega
  have step (n : ℕ) : d (n+2) + (e (i+n) : ℤ) = d n + d (n+1) + (e (j+n) : ℤ) := by
    dsimp [d]
    rw [← Nat.add_assoc j n 2,← Nat.add_assoc i n 2,
        ← Nat.add_assoc j n 1,← Nat.add_assoc i n 1]
    have := recEq (i+n)
    have := recEq (j+n)
    omega
  have move (n : ℕ) : d (n+1) ≤ d (n+3) + 1 - d (n+2) ∧
      2*d (n+2)+d (n+1)+3 ≤ d (n+4)+e (i+n+1)+e (i+n+2) := by
    have p := step (n+1)
    have q := step (n+2)
    rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1] at p
    rw [← Nat.add_assoc i n 2,← Nat.add_assoc j n 2] at q
    have := h.pos (j+n+1)
    have t := (g (j+n+1)).2
    have u := (g (i+n+1)).1
    norm_num [Nat.add_assoc] at p q t u ⊢
    have a0 := h.pos (j+(n+1))
    omega
  have pair (k : ℕ) : 0 ≤ d (2*k+1) ∧ 1 ≤ d (2*k+2) := by
    induction k with
    | zero =>
      have z := step 0
      have d0 : d 0 = 0 := by simp [d,a]
      have d1 : d 1 = 0 := by simp [d,b]
      norm_num at z ⊢
      omega
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_assoc,Nat.add_assoc]
      norm_num
      have := move (2*k)
      have := (g (i+2*k+1)).1
      have := (g (i+2*k+2)).1
      omega
  have upper (k : ℕ) : d (2*k+2) ≤ 1 := by
    by_contra! big
    have grow (n : ℕ) : (n:ℤ)+2 ≤ d (2*(k+n)+2) := by
      induction n with
      | zero => simpa using (show 2 ≤ d (2*k+2) by omega)
      | succ n ih =>
        rw [← Nat.add_assoc, Nat.mul_succ,Nat.add_assoc]
        norm_num
        have := move (2*(k+n))
        have := (pair (k+n)).1
        have := (g (i+2*(k+n)+1)).1
        have := (g (i+2*(k+n)+2)).1
        omega
    have := grow (2*B).toNat
    have := cap (2*(k+(2*B).toNat)+2)
    omega
  have twos (k : ℕ) : e (i+2*k+1)=2 ∧ e (i+2*k+2)=2 := by
    have t := upper (k+1)
    rw [Nat.mul_succ,Nat.add_assoc] at t
    norm_num at t
    have := pair k
    have := move (2*k)
    have := (g (i+2*k+1)).1
    have := (g (i+2*k+2)).1
    omega
  have tail (n : ℕ) : e (i+1+n) = 2 := by
    rcases Nat.even_or_odd n with ⟨k,r⟩|⟨k,r⟩
    · rw [show i+1+n=i+2*k+1 by omega]
      exact (twos k).1
    · rw [show i+1+n=i+2*k+2 by omega]
      exact (twos k).2
  have q : i+1=i+2 := distinct h hu fun n => by
    rw [tail,show i+2+n=i+1+(n+1) by omega,tail]
  omega

theorem highLow_heavy (hx : Marks x e) (unb : HasUnboundedOrbit (x 0))
    (g : HighLow e) : ¬ Lift e := by
  rintro ⟨c,B,bc,r⟩
  obtain ⟨i,j,ne,a,b⟩ := repeat_pair bc
  have eq (k : ℕ) : c (2*i+k) = c (2*j+k) ∧ c (2*i+k+1) = c (2*j+k+1) := by
    induction k with
    | zero => exact ⟨a,b⟩
    | succ k ih =>
      have p := highLow_first hx unb bc r g _ _ ih.1 ih.2
      have q := highLow_first hx unb bc r g _ _ ih.1.symm ih.2.symm
      have := r (2*i+k)
      have := r (2*j+k)
      exact ⟨ih.2,by change c (2*i+k+2) = c (2*j+k+2); omega⟩
  have same : 2*i=2*j := distinct hx unb fun k => by
    have p := eq k
    exact le_antisymm (le_of_not_gt (highLow_first hx unb bc r g _ _ p.1.symm p.2.symm))
      (le_of_not_gt (highLow_first hx unb bc r g _ _ p.1 p.2))
  omega

include h bound recEq in
private theorem packet_first (g : Packet e) (i j : ℕ)
    (a : c (2*i) = c (2*j)) (b : c (2*i+1) = c (2*j+1)) : ¬e (2*i) < e (2*j) := by
  intro lt
  let d (n : ℕ) := c (2*j+n) - c (2*i+n)
  have cap (n : ℕ) : d n ≤ 2*B := by
    dsimp [d]
    have := bound (2*j+n)
    have := bound (2*i+n)
    omega
  have step (n : ℕ) : d (n+2) + (e (2*i+n) : ℤ) = d n + d (n+1) + (e (2*j+n) : ℤ) := by
    dsimp [d]
    rw [← Nat.add_assoc (2*j) n 2,← Nat.add_assoc (2*i) n 2,
        ← Nat.add_assoc (2*j) n 1,← Nat.add_assoc (2*i) n 1]
    have := recEq (2*i+n)
    have := recEq (2*j+n)
    omega
  have move (n : ℕ) : d (2*n) + d (2*n+1) ≤ d (2*n+2)+1 ∧
      d (2*n+3) = d (2*n) + 2*d (2*n+1) := by
    have p := step (2*n)
    have q := step (2*n+1)
    rw [← Nat.add_assoc (2*i) (2*n) 1,← Nat.add_assoc (2*j) (2*n) 1] at q
    have v := g (i+n)
    have w := g (j+n)
    rw [Nat.mul_add] at v w
    have ca := h.pos (2*i+2*n+1)
    have cb := h.pos (2*j+2*n)
    norm_num [Nat.add_assoc] at p q ca cb v w ⊢
    omega
  have low : 0 ≤ d 4 ∧ 1 ≤ d 5 := by
    have z := step 0
    have d0 : d 0 = 0 := by simp [d,a]
    have d1 : d 1 = 0 := by simp [d,b]
    have mo := move 0
    have mo' := move 1
    norm_num at z mo mo'
    omega
  have grow (k : ℕ) : 0 ≤ d (2*k+4) ∧ (k:ℤ)+1 ≤ d (2*k+5) := by
    induction k with
    | zero => simpa using low
    | succ k ih =>
      have z := move (k+2)
      rw [Nat.mul_add,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc] at z
      rw [Nat.mul_succ,Nat.add_assoc,Nat.add_assoc]
      norm_num at z ⊢
      omega
  have := grow (2*B).toNat
  have := cap (2*(2*B).toNat+5)
  omega

theorem packet_heavy (hx : Marks x e) (unb : HasUnboundedOrbit (x 0))
    (g : Packet e) : ¬ Lift e := by
  rintro ⟨c,B,bc,r⟩
  obtain ⟨i,j,ne,a,b⟩ := repeat_pair bc
  have advance (p q : ℕ) (l : c (2*p)=c (2*q)) (m : c (2*p+1)=c (2*q+1)) :
      e (2*p)=e (2*q) ∧ e (2*p+1)=e (2*q+1) ∧
      c (2*p+2)=c (2*q+2) ∧ c (2*p+3)=c (2*q+3) := by
    have := packet_first hx bc r g p q l m
    have := packet_first hx bc r g q p l.symm m.symm
    have := g p
    have := g q
    have := r (2*p)
    have := r (2*q)
    have rp := r (2*p+1)
    have rq := r (2*q+1)
    norm_num [Nat.add_assoc] at rp rq
    omega
  have eq (k : ℕ) : c (2*(i+k)) = c (2*(j+k)) ∧ c (2*(i+k)+1) = c (2*(j+k)+1) := by
    induction k with
    | zero => exact ⟨a,b⟩
    | succ k ih =>
      have z := (advance _ _ ih.1 ih.2).2.2
      rw [← Nat.add_assoc,← Nat.add_assoc j k 1,Nat.mul_succ,Nat.mul_succ 2 (j+k)]
      exact z
  have same : 2*i=2*j := distinct hx unb fun k => by
    rcases Nat.even_or_odd k with ⟨n,rn⟩|⟨n,rn⟩
    · rw [show 2*i+k=2*(i+n) by omega, show 2*j+k=2*(j+n) by omega]
      exact (advance _ _ (eq n).1 (eq n).2).1
    · rw [show 2*i+k=2*(i+n)+1 by omega, show 2*j+k=2*(j+n)+1 by omega]
      exact (advance _ _ (eq n).1 (eq n).2).2.1
  omega

#print axioms distinct
#print axioms highLow_heavy
#print axioms packet_heavy

end CollatzConjecture.HLScopeLift
