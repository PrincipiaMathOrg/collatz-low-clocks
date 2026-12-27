import Collatz.Ledger.HLRestartDyadic

/-!
# A finite decoder of the output gaps certifies a primary gain

For a realized path, equal endpoint states and equal observations
on two segments of equal length must determine the source symbols.
There is no assumption of a prefix code or deterministic decoder.
-/

namespace CollatzConjecture.HLRestartDecode

open HLScopeFilter HLPriority HLPrimePacket HLResidue HLRestartDyadic

variable {Q A B : Type} {q : ℕ → Q} {h : ℕ → A} {v : ℕ → B}

def Decode (q : ℕ → Q) (h : ℕ → A) (v : ℕ → B) : Prop :=
  ∀ i j d : ℕ, q i = q j → q (i+d) = q (j+d) →
    (∀ n < d, v (i+n) = v (j+n)) → ∀ n < d, h (i+n) = h (j+n)

theorem free [Finite Q] (a : Free h) (r : Decode q h v) : Free v := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  have no {i j : ℕ} (lt : i < j) (b : ∀ n, v (i+n) = v (j+n)) : False := by
    let d := j-i
    have dp : 0 < d := by unfold d; omega
    have rep (s n : ℕ) : v (i+n) = v (i+s*d+n) := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Nat.succ_mul]
        have t := b (s*d+n)
        rw [← Nat.add_assoc i (s*d) n] at t
        exact ih.trans (by rwa [show i+(s*d+d)+n=j+(s*d+n) by unfold d; omega])
    let I := Fin (Fintype.card (Q × Q) + 1)
    let u (s : I) := i + s.val*d
    have mismatch (s : I × I) :
        ∃ n, s.1 ≠ s.2 → h (u s.1+n) ≠ h (u s.2+n) := by
      by_contra! h0
      have c := a (u s.1) (u s.2) (fun n => (h0 n).2)
      exact (h0 0).1 (Fin.ext (Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel c)))
    choose gap hg using mismatch
    let N := Finset.univ.sup gap + 1
    let code (s : I) := (q (u s),q (u s+N))
    have inj : Function.Injective code := by
      intro s t eq
      have e := Prod.mk.inj eq
      by_contra ne
      have bound : gap (s,t) < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := gap) (Finset.mem_univ _))
      exact hg (s,t) ne
        (r (u s) (u t) N e.1 e.2 (fun n _ => (rep s.val n).symm.trans (rep t.val n))
          _ bound)
    have cap := Fintype.card_le_of_injective code inj
    simp [I] at cap
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun z => no z (fun n => (eq n).symm)))
    (le_of_not_gt (fun z => no z eq))

variable {x e y f v' : Seq} {k : ℕ} {L : List Test}

theorem unbounded (hy : Marks y f) (g : Good k f) : HasUnboundedOrbit (y 0) := by
  have odd (i : ℕ) : ¬ Even (y i) := by
    have w := hy.step i
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (hy.pos i).ne'
    rw [ha,pow_succ',mul_assoc] at w
    rw [Nat.even_iff]
    omega
  have le (i j : ℕ) (eq : y i = y j) : f i ≤ f j := by
    by_contra! bad
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt bad
    have a := hy.step i
    rw [eq,← hy.step j,hd,show f j+d+1=f j+(d+1) by omega,pow_add,mul_assoc] at a
    have t := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^f j) a
    apply odd (j+1)
    rw [← t,pow_succ',mul_assoc,Nat.even_iff]
    omega
  have inj : Function.Injective y := by
    intro i j z
    have eq (n : ℕ) : y (i+n)=y (j+n) := by
      induction n with
      | zero => exact z
      | succ n ih =>
        have c := hy.step (i+n)
        rw [ih,← hy.step (j+n),le_antisymm (le _ _ ih) (le _ _ ih.symm)] at c
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^f (j+n)) c
    exact g i j (fun n => congrArg (fun z => z % 2^(k+1))
      (le_antisymm (le _ _ (eq n)) (le _ _ (eq n).symm)))
  intro B
  obtain ⟨i,hi⟩ : ∃ i, B < y i := by
    by_contra! bad
    obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i => (⟨y i,by have := bad i; omega⟩ : Fin (B+1)))
    exact ne (inj (congrArg Fin.val same))
  obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate (date f i) (y 0)
  exact ⟨t,by rw [ht,hy.hit]; exact hi⟩

theorem entry [Finite Q] (hy : Marks y f)
    (a : Free h) (r : Decode q h (fun n => f n % 2^(k+1))) :
    Available (Good k) :=
  ⟨y,f,hy,unbounded hy (k := k) (free a r),free a r⟩

theorem transfer [Finite Q] (s : Preferred chain L x e) (m : chain ∈ L)
    (w : keep (tests L) e v') (hy : Marks y f)
    (a : Free h) (r : Decode q h (fun n => f n % 2^(k+1))) :
    Good k v' :=
  retained s m w (entry hy a r)

#print axioms free
#print axioms unbounded
#print axioms entry
#print axioms transfer

end CollatzConjecture.HLRestartDecode
