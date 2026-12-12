import Collatz.Community.Ledger.TriplingReturnIsolation
import Collatz.Community.Ledger.TriplingSparseWitness

/-! Cofactor induction with forward returns to higher crests. -/
namespace CollatzConjecture.TriplingCofactorWindows
open Function OneFamilyChainEndToEnd TriplingReturnWindows TriplingReturnIsolation

def Lower (m x : ℕ) : Prop :=
  ∃ u a i j : ℕ, Odd u ∧ u < m ∧ 0 < crest u a ∧
    shortcutStep^[i] x = shortcutStep^[j] (crest u a)

def Ticket (m h W : ℕ) : Prop :=
  Returns m h W ∨
    (Lower m (crest m h) ∧ ∃ k, h < k ∧ k ≤ h+W ∧ Lower m (crest m k))

def AllTickets : Prop :=
  ∀ m, Odd m → ∃ W, ∀ h, 0 < crest m h → Ticket m h W

private theorem normalized {x : ℕ} (p : 0 < x) :
    ∃ u a, Odd u ∧ u ≤ x+1 ∧ 0 < crest u a ∧ shortcutStep^[a] x = crest u a := by
  obtain ⟨a,u,ou,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show x+1 ≠ 0 by omega)
  have up : 0 < u := by obtain ⟨v,h⟩ := ou; omega
  have le := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) a)
  have b := Nat.le_mul_of_pos_left u (Nat.two_pow_pos a)
  refine ⟨u,a,ou,by omega,by unfold crest; omega,?_⟩
  calc
    _ = shortcutStep^[a] (2^a*u-1) := by rw [←eq,Nat.add_sub_cancel]
    _ = _ := ForwardFreeHalving.iterate_pow_two a u up

theorem small {m x y i : ℕ} (eq : shortcutStep^[i] x=y)
    (pos : 0 < y) (le : y+1 < m) : Lower m x := by
  obtain ⟨u,a,ou,lt,pu,h⟩ := normalized pos
  refine ⟨u,a,a+i,0,ou,by omega,pu,?_⟩
  rw [iterate_add_apply,eq,h,iterate_zero_apply]

private theorem pay_lower {m x : ℕ}
    (ih : ∀ u < m, Odd u → ∀ a, 0 < crest u a → ReachesOne (crest u a))
    (l : Lower m x) : ReachesOne x := by
  obtain ⟨u,a,i,j,ou,lt,p,e⟩ := l
  have inv := reachesOne_shortcut_invariant
  apply (label_iterate inv i x).mpr
  rw [e]
  exact (label_iterate inv j _).mp (ih u lt ou a p)

private theorem anchor (m : ℕ) (om : Odd m)
    (ih : ∀ u < m, Odd u → ∀ a, 0 < crest u a → ReachesOne (crest u a)) :
    ∃ r, 0 < crest m r ∧ ReachesOne (crest m r) ∧ ∀ h, 0 < crest m h → r ≤ h := by
  by_cases one : m=1
  · subst m
    refine ⟨1,by decide,?_,?_⟩
    · exact (reachesOne_iff_shortcut _).mpr ⟨1,by decide⟩
    · intro h ph
      cases h with
      | zero => exact False.elim ((by decide : ¬ 0 < crest 1 0) ph)
      | succ n => omega
  obtain ⟨v,hv⟩ := om
  have e : crest m 0=2*v := by simp [crest,hv]
  refine ⟨0,by rw [e]; omega,pay_lower ih ?_,fun _ _ => Nat.zero_le _⟩
  apply small (y:=v) (i:=1) _ (by omega) (by omega)
  rw [e,iterate_one]
  simp [shortcutStep]

theorem collatz_iff_tickets : (∀ n, 0 < n → ReachesOne n) ↔ AllTickets := by
  constructor
  · intro all m om
    refine ⟨1,fun h p => Or.inl ?_⟩
    have q : 0 < crest m (h+1) := by
      unfold crest at *
      rw [pow_succ,show 3^h*3*m=3*(3^h*m) by ring]
      omega
    obtain ⟨a,ha⟩ := (reachesOne_iff_shortcut _).mp (all _ p)
    obtain ⟨b,hb⟩ := (reachesOne_iff_shortcut _).mp (all _ q)
    exact ⟨h+1,by omega,le_rfl,a,b,ha.trans hb.symm⟩
  intro tickets
  have inv := reachesOne_shortcut_invariant
  have sync : ∀ x y t, shortcutStep^[t] x = shortcutStep^[t] y → (ReachesOne x ↔ ReachesOne y) := by
    intro x y t e
    rw [label_iterate inv t x,label_iterate inv t y,e]
  have full (m : ℕ) (om : Odd m) : ∀ a, 0 < crest m a → ReachesOne (crest m a) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      obtain ⟨r,pr,base,floor⟩ := anchor m om ih
      obtain ⟨W,get⟩ := tickets m om
      have jump (H : ℕ) (lo : r ≤ H) : ReachesOne (crest m H) ↔ ReachesOne (crest m (H+1)) := by
        by_contra bad
        obtain ⟨h,lh,iso⟩ := isolation sync om bad W
        have le := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (show 0 < 3 by decide) (lo.trans lh))
        have p : 0 < crest m h := by unfold crest at pr ⊢; omega
        rcases get h p with ⟨k,lt,up,i,j,e⟩|⟨l,k,lt,up,u⟩
        · have f := label_iterate inv i (crest m h)
          rw [e] at f
          exact iso k lt up (f.trans (label_iterate inv j _).symm)
        · exact iso k lt up (iff_of_true (pay_lower ih l) (pay_lower ih u))
      intro a pa
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (floor a pa)
      clear pa
      induction i with
      | zero => exact base
      | succ i hi => exact (jump (r+i) (by omega)).mp hi
  intro n pn
  obtain ⟨u,a,ou,_,p,e⟩ := normalized pn
  exact (label_iterate inv a n).mpr (e.symm ▸ full u ou a p)


private theorem halves (a q : ℕ) : shortcutStep^[a] (2^a*q) = q := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, show 2^a*2*q=2*(2^a*q) by ring,iterate_succ_apply]
    have e (v : ℕ) : shortcutStep (2*v)=v := by simp [shortcutStep]
    rw [e,ih]

private theorem twos (L q : ℕ) : shortcutStep^[2*L] (2^(2*L)*q+2) = 3^L*q+2 := by
  induction L generalizing q with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, pow_add, iterate_add_apply _ (2*L) 2]
    have e (v : ℕ) : shortcutStep^[2] (2+2^2*v) = 2+3*v := by
      rw [shortcutIterate_add_pow,show shortcutStep^[2] 2=2 by decide,
        show shortcutSlope 2 2=3 by decide]
    rw [show 2^(2*L)*2^2*q+2=2+2^2*(2^(2*L)*q) by ring,e,
        show 2+3*(2^(2*L)*q)=2^(2*L)*(3*q)+2 by ring,ih,pow_succ]
    ring

/-- The simultaneous small endpoints use no orbit conjecture. -/
theorem deep {h m q : ℕ} (p : 0 < q)
    (shape : 3^h*m=1+2^(8*(h+2))*q) :
    Lower m (crest m h) ∧ Lower m (crest m (h+1)) := by
  let L := 4*(h+2)
  have eq : 3^h*m=1+2^(2*L)*q := by rwa [show 2*L=8*(h+2) by dsimp [L]; omega]
  have big : 3^(L+1)*q+3 < m := by
    have e := Nat.pow_lt_pow_left (show (3:ℕ)^5 < 2^8 by decide) (show h+2≠0 by omega)
    rw [←pow_mul,←pow_mul] at e
    have b : 3^(L+1)*q+3 ≤ 3^(L+2)*q := by
      have lo := Nat.le_mul_of_pos_right (3^L) p
      have pc : 0 < 3^L := by positivity
      rw [show L+2=L+1+1 by omega,pow_succ 3 (L+1),pow_succ 3 L]
      rw [show 3^L*3*q=3*(3^L*q) by ring,show 3^L*3*3*q=9*(3^L*q) by ring]
      omega
    apply Nat.lt_of_mul_lt_mul_left (a:=3^h)
    calc
      _ ≤ 3^h * (3^(L+2)*q) := Nat.mul_le_mul_left _ b
      _ = 3^(5*(h+2))*q := by rw [←mul_assoc,←pow_add,show h+(L+2)=5*(h+2) by dsimp [L]; omega]
      _ < 2^(8*(h+2))*q := Nat.mul_lt_mul_of_pos_right e p
      _ < 3^h*m := by omega
  constructor
  · have a : crest m h = 2^(2*L)*q := by unfold crest; omega
    have lo := Nat.le_mul_of_pos_left q (show 0 < 3^(L+1) by positivity)
    rw [a]
    exact small (halves _ _) p (by omega)
  · have a : crest m (h+1)=2^(2*L)*(3*q)+2 := by
      unfold crest
      rw [pow_succ,show 3^h*3*m=3*(3^h*m) by ring,eq,show 2^(2*L)*(3*q)=3*(2^(2*L)*q) by ring]
      omega
    have le : 3^L*(3*q)+2+1 < m := by rw [← mul_assoc,← pow_succ]; omega
    rw [a]
    exact small (twos _ _) (by omega) le

/-- Despite both lower-cofactor certificates, no later level whatsoever
can give an ordinary meeting with both clocks bounded by h. -/
theorem no_early {h m q k i j : ℕ}
    (shape : 3^h*m=1+2^(8*(h+2))*q) (hk : h < k) (hi : i ≤ h) (hj : j ≤ h)
    (e : shortcutStep^[i] (crest m h) = shortcutStep^[j] (crest m k)) : False := by
  have ph : 0 < 3^h*m := by omega
  have a : crest m h+1=1*(3^h*m) := by unfold crest; omega
  have b : crest m k+1=3^(k-h)*(3^h*m) := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hk.le]
    unfold crest
    have mp : 0 < m := Nat.pos_of_mul_pos_left ph
    have : 0 < 3^k*m := by positivity
    omega
  have width : 3^max i j ≤ 3^h*m :=
    (Nat.pow_le_pow_right (by decide) (max_le hi hj)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left ph))
  have ij := (TriplingMersennePostSynchronization.synchronize a b
    (by decide) ((by decide : Odd (3:ℕ)).pow) width e).1
  subst j
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show i ≤ 8*(h+2) by omega)
  have l : crest m h=2^i*(2^r*q) := by
    rw [←mul_assoc,←pow_add,←hr]
    unfold crest; omega
  have gt : crest m h < crest m k := by
    have lt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (show 1 < 3 by decide) hk)
      (Nat.pos_of_mul_pos_left ph)
    unfold crest; omega
  rw [l,halves] at e
  have loss := TriplingSparseWitness.half_bound i (crest m k)
  rw [←e,←l] at loss
  omega

def Remaining : Prop :=
  ∀ m, Odd m → ∃ W, 0 < W ∧ ∀ h, 0 < crest m h →
    ¬ (∃ q, 0 < q ∧ 3^h*m=1+2^(8*(h+2))*q) → Ticket m h W

theorem reduction : (∀ n, 0 < n → ReachesOne n) ↔ Remaining := by
  constructor
  · intro all m om
    refine ⟨1,by decide,fun h p _ => Or.inl ?_⟩
    have q : 0 < crest m (h+1) := by
      unfold crest at *
      rw [pow_succ,show 3^h*3*m=3*(3^h*m) by ring]
      omega
    obtain ⟨a,ha⟩ := (reachesOne_iff_shortcut _).mp (all _ p)
    obtain ⟨b,hb⟩ := (reachesOne_iff_shortcut _).mp (all _ q)
    exact ⟨h+1,by omega,le_rfl,a,b,ha.trans hb.symm⟩
  intro rest
  apply collatz_iff_tickets.mpr
  intro m om
  obtain ⟨W,pw,r⟩ := rest m om
  refine ⟨W,fun h ph => ?_⟩
  by_cases ok : ∃ q, 0 < q ∧ 3^h*m=1+2^(8*(h+2))*q
  · obtain ⟨q,p,e⟩ := ok
    obtain ⟨a,b⟩ := deep p e
    exact Or.inr ⟨a,h+1,by omega,by omega,b⟩
  exact r h ph ok

#print axioms reduction
#print axioms collatz_iff_tickets
#print axioms deep
#print axioms no_early
end CollatzConjecture.TriplingCofactorWindows
