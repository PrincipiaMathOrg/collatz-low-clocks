import Collatz.Community.Ledger.TriplingCofactorWindows
import Collatz.Community.Ledger.TriplingForwardPrice

/-! Reset the physical budget after every settled level, and at height zero.
The comparison at 4u is still cheaper in every case that needs it. -/
namespace CollatzConjecture.TriplingForwardReset
open Function OneFamilyChainEndToEnd TriplingReturnWindows
open TriplingForwardPrice (Meet Stop Edge bound stopped shift budget)
set_option maxHeartbeats 1500000

def Reset (m h : ℕ) := h = 0 ∨ Stop (3^h*m) ∨
    shortcutStep^[80] (crest m h) = shortcutStep^[80] (crest m (h+1))

instance (m h : ℕ) : Decidable (Reset m h) := by unfold Reset; infer_instance

def base (m : ℕ) : ℕ → ℕ
  | 0 => m
  | 1 => 2*m
  | h+2 => if Reset m h then 2^(h+2)*m else base m h

def weight (m h : ℕ) := 64*base m h + TriplingForwardPrice.dist (3^h*m)

theorem cap (m h : ℕ) : base m h ≤ 2^h*m := by
  induction h using Nat.twoStepInduction with
  | zero => simp [base]
  | one => simp [base]
  | more h a b =>
    rw [base]
    split
    · exact le_rfl
    · exact a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem carry {m h : ℕ} (hn : ¬ Reset m h) : weight m (h+2) < weight m h := by
  have off : ¬ Stop (3^h*m) := fun s => hn (Or.inr (Or.inl s))
  unfold weight
  rw [base,ite_eq_right hn,show 3^(h+2)*m=9*(3^h*m) by rw [pow_add]; ring,shift off]
  omega

theorem old_budget (m h : ℕ) : TriplingForwardPrice.price m h ≤ 2^133*base m h := by
  induction h using Nat.twoStepInduction with
  | zero => simpa [base] using (budget m 0).2
  | one => simpa [base] using (budget m 1).2
  | more h a b =>
    rw [base]
    split
    · exact (budget m _).2
    · rename_i hn
      by_cases mp : 0 < m
      · exact (TriplingForwardPrice.cheaper mp (fun s => hn (Or.inr (Or.inl s)))).le.trans a
      · simp [show m=0 by omega,TriplingForwardPrice.price]

def Paid (u x : ℕ) := ∃ y, 0 < y ∧ (y+1)/2 < u ∧ Meet x y

theorem preserve {m h x : ℕ} (old : TriplingForwardPrice.Funded (TriplingForwardPrice.price m h) x) :
    Paid (base m h) x := by
  obtain ⟨y,p,b,e⟩ := old
  exact ⟨y,p,Nat.lt_of_mul_lt_mul_left (b.trans_le (old_budget m h)),e⟩

def Below (v : ℕ) := ∀ m h, Odd m → 1 < 2^h*m → weight m h < v → Edge m h

private theorem label {x y : ℕ} (e : Meet x y) : ReachesOne x ↔ ReachesOne y := by
  obtain ⟨i,j,e⟩ := e
  have a := label_iterate reachesOne_shortcut_invariant i x
  rw [e] at a
  exact a.trans (label_iterate reachesOne_shortcut_invariant j y).symm


theorem interval {m₀ h₀ : ℕ} (low : Below (weight m₀ h₀)) (n : ℕ) (p : 0 < n)
    (cash : (n+1)/2 < base m₀ h₀) : ReachesOne n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases small : n=1
    · subst n; exact (reachesOne_iff_shortcut _).mpr ⟨0,rfl⟩
    by_cases ev : Even n
    · apply (reachesOne_shortcut_invariant _).mpr
      rw [shortcutStep,ite_eq_left ev]
      exact ih (n/2) (by omega) (by omega) (by omega)
    rw [Nat.even_iff] at ev
    let u := (n+1)/2
    have u1 : 1 < u := by dsimp [u]; omega
    have en : n+1=2*u := by dsimp [u]; omega
    obtain ⟨a,m,om,e⟩ := Nat.exists_eq_two_pow_mul_odd (show u ≠ 0 by omega)
    have mp : 0 < m := by obtain ⟨z,hz⟩ := om; omega
    have cmp : Edge m a := low m a om (by omega) (by
      have := bound (3^a*m)
      have := cap m a
      unfold weight
      dsimp [u] at e
      omega)
    have f (d : ℕ) : ReachesOne (2^d*m-1) ↔ ReachesOne (crest m d) := by
      have link := label_iterate reachesOne_shortcut_invariant d (2^d*m-1)
      rw [ForwardFreeHalving.iterate_pow_two _ _ mp] at link
      exact link
    have eq : n=2^(a+1)*m-1 := by rw [pow_succ,show 2^a*2*m=2*(2^a*m) by ring]; omega
    rw [eq]
    exact (f _).mpr (cmp.mp ((f a).mp (ih _ (by omega) (by omega) (by omega))))


theorem pay {m h x : ℕ} (low : Below (weight m h)) (f : Paid (base m h) x) : ReachesOne x := by
  obtain ⟨y,p,b,e⟩ := f
  exact (label e).mpr (interval low _ p b)

theorem zero {m : ℕ} (om : Odd m) (p : 1 < m) (low : Below (weight m 0)) : Edge m 0 := by
  obtain ⟨v,hv⟩ := om
  have e : crest m 0=m-1 := by unfold crest; simp
  have f : crest m (0+1)=2*(3*v+1) := by change 3*m-1=2*(3*v+1); omega
  unfold Edge
  rw [e,f]
  apply iff_of_true
  · exact interval low _ (by omega) (by rw [base]; omega)
  · apply (reachesOne_shortcut_invariant _).mpr
    rw [show shortcutStep (2*(3*v+1))=3*v+1 by simp [shortcutStep]]
    exact interval low _ (by omega) (by rw [base]; omega)

def Remaining : Prop :=
  ∀ m h, Odd m → 1 < 2^h*m → ¬ Reset m h →
    ¬ Meet (crest m h) (crest m (h+1)) →
    ¬ Meet (crest m h) (crest m (h+3)) →
    ¬ (Paid (base m h) (crest m h) ∧
       (Paid (base m h) (crest m (h+1)) ∨ Paid (base m h) (crest m (h+3)))) →
    Below (weight m h) → Edge m h

theorem close (rest : Remaining) (m h : ℕ) (om : Odd m) (p : 1 < 2^h*m)
    (low : Below (weight m h)) : Edge m h := by
  let c := 3^h*m
  have oc : Odd c := ((by decide : Odd (3:ℕ)).pow).mul om
  have e : crest m (h+1)=3*c-1 := by unfold crest; dsimp [c]; rw [pow_succ]; ring_nf
  by_cases off : Reset m h
  · rcases off with rfl|hit|short
    · exact zero om (by simpa using p) low
    · apply label
      rw [e]
      exact stopped oc hit
    · exact label ⟨80,80,short⟩
  have hit : ¬ Stop c := fun s => off (Or.inr (Or.inl s))
  by_cases one : Meet (crest m h) (crest m (h+1))
  · exact label one
  have via (link : ReachesOne (crest m h) ↔ ReachesOne (crest m (h+3))) : Edge m h := by
    have mp : 0 < m := by obtain ⟨v,hv⟩ := om; omega
    have high := low m (h+2) om (by
      rw [show 2^(h+2)*m=4*(2^h*m) by rw [pow_add]; ring]; omega) (carry off)
    have middle : Edge m (h+1) := by
      apply label
      rw [e,show crest m (h+1+1)=3*(3*c)-1 by unfold crest; dsimp [c]; rw [pow_succ,pow_succ]; ring_nf]
      have a : c%4=1 := by unfold Stop at hit; omega
      exact ⟨2,2,ForwardFreeHalving.two_meet _ (by omega)⟩
    exact link.trans (high.symm.trans middle.symm)
  by_cases three : Meet (crest m h) (crest m (h+3))
  · exact via (label three)
  by_contra no
  apply no
  apply rest m h om p off one three _ low
  intro funded
  rcases funded with ⟨l,r|r⟩
  · exact absurd (iff_of_true (pay low l) (pay low r)) no
  · exact absurd (via (iff_of_true (pay low l) (pay low r))) no

theorem reduction : (∀ n, 0 < n → ReachesOne n) ↔ Remaining := by
  constructor
  · intro all m h om p _ _ _ _ _
    have a := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) h)
    unfold Edge crest
    rw [pow_succ,show 3^h*3*m=3*(3^h*m) by ring]
    exact iff_of_true (all _ (by omega)) (all _ (by omega))
  intro rest n pn
  have below (v : ℕ) : Below v := by
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro m h om p lt
      exact close rest m h om p (ih _ lt)
  exact interval (below (weight (n+2) 0)) n pn (by rw [base]; omega)

#print axioms carry
#print axioms preserve
#print axioms interval
#print axioms close
#print axioms reduction
end CollatzConjecture.TriplingForwardReset
