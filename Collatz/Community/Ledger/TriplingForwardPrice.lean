import Collatz.Community.Ledger.TriplingReturnWindows
/-! A natural rank for the comparison at u that can always afford
the comparison at 4u unless an ordinary meeting has already closed it. -/
namespace CollatzConjecture.TriplingForwardPrice
open Function TriplingReturnWindows OneFamilyChainEndToEnd
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def Stop (c : ℕ) := c%4≠1 ∨ c%512=185 ∨ c%512=237
instance (c : ℕ) : Decidable (Stop c) := by unfold Stop; infer_instance

private theorem cover (c : ℕ) : ∃ i < 64, Stop (9^i*c) := by
  by_cases hit : c%4=1
  · let r := if c%8=1 then 185 else 237
    have r8 : r%8=c%8 := by dsimp [r]; split <;> omega
    have oc : Odd c := ⟨c/2,by omega⟩
    have cop : (2^9).Coprime c := oc.coprime_two_left.pow_left _
    let y := (Nat.chineseRemainder cop r 0).val
    have hy : y ≡ r [MOD 2^9] := (Nat.chineseRemainder cop r 0).property.1
    have yc : c ∣ y := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder cop r 0).property.2
    obtain ⟨v,hv⟩ := yc
    rw [hv] at hy
    have v8 : v%8=1 := by
      have h : c*v ≡ c*1 [MOD 8] := by
        rw [mul_one]
        exact (hy.of_dvd (by decide : 8 ∣ 2^9)).trans (show r ≡ c [MOD 8] from r8)
      exact Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 8 c from
        oc.coprime_two_left.pow_left 3) h
    obtain ⟨j,hj,_⟩ := TriplingMersenneIndexPrecision.full_image 6 v v8
    let k := 125+2187*j.val
    have eq : TriplingMersenneIndexPrecision.centerPower j = 9^k := by
      unfold TriplingMersenneIndexPrecision.centerPower
      rw [show 250+4374*j.val=2*k by dsimp [k]; omega,pow_mul]; rfl
    rw [eq] at hj
    have a : 9^(k%64) ≡ 9^k [MOD 2^9] :=
      (TriplingMersenneIndexPrecision.nine_powers 6 _ _).mpr
        (show k%64 ≡ k [MOD 64] by simp [Nat.ModEq])
    refine ⟨k%64,Nat.mod_lt _ (by decide),?_⟩
    have endpt := ((a.trans hj).mul_left c).trans hy
    rw [mul_comm] at endpt
    change (9^(k%64)*c)%512=r%512 at endpt
    unfold Stop
    dsimp [r] at endpt
    split at endpt <;> omega
  · exact ⟨0,by decide,Or.inl (by simpa using hit)⟩

def dist (c : ℕ) := Nat.find (cover c)
theorem bound (c : ℕ) : dist c < 64 := (Nat.find_spec (cover c)).1

theorem shift {c : ℕ} (hn : ¬ Stop c) : dist c = dist (9*c)+1 := by
  have spec (x : ℕ) : Stop (9^dist x*x) := (Nat.find_spec (cover x)).2
  have step (k : ℕ) : 9^(k+1)*c=9^k*(9*c) := by ring
  have s := spec c
  cases e : dist c with
  | zero => rw [e,pow_zero,one_mul] at s; contradiction
  | succ k =>
    rw [e,step] at s
    have u : dist (9*c) ≤ k := Nat.find_min' (cover (9*c))
      ⟨by have := bound c; omega,s⟩
    have v : dist c ≤ dist (9*c)+1 := Nat.find_min' (cover c)
      ⟨by have := bound c; omega, by rw [step]; exact spec _⟩
    omega

def price (m h : ℕ) :=
  let d := dist (3^h*m)
  (64+d)*4^d*(2^h*m)

theorem budget (m h : ℕ) :
    64*(2^h*m) ≤ price m h ∧ price m h ≤ 2^133*(2^h*m) := by
  let d := dist (3^h*m)
  have le : d ≤ 63 := Nat.le_of_lt_succ (bound _)
  have p : 0 < 4^d := by positivity
  have upper : (64+d)*4^d ≤ 2^133 := by
    calc
      _ ≤ 128*4^63 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) le)
      _ = _ := by decide
  exact ⟨Nat.mul_le_mul_right _ ((show 64 ≤ 64+d by omega).trans
    (Nat.le_mul_of_pos_right _ p)),Nat.mul_le_mul_right _ upper⟩

theorem cheaper {m h : ℕ} (mp : 0 < m) (hn : ¬ Stop (3^h*m)) :
    price m (h+2) < price m h := by
  let d := dist (9*(3^h*m))
  unfold price
  rw [show 3^(h+2)*m=9*(3^h*m) by rw [pow_add]; ring,shift hn]
  change (64+d)*4^d*(2^(h+2)*m)<(64+(d+1))*4^(d+1)*(2^h*m)
  rw [show (64+d)*4^d*(2^(h+2)*m)=(64+d)*4^(d+1)*(2^h*m) by rw [pow_succ,pow_add]; ring]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega)
    (by positivity)) (by positivity)

def Meet (x y : ℕ) := ∃ i j : ℕ, shortcutStep^[i] x=shortcutStep^[j] y

theorem stopped {c : ℕ} (oc : Odd c) (s : Stop c) : Meet (c-1) (3*c-1) := by
  rcases s with a|a|a
  · exact ⟨2,2,ForwardFreeHalving.two_meet c (by obtain ⟨v,hv⟩ := oc; omega)⟩
  · refine ⟨9,9,?_⟩
    rw [show c-1=184+2^9*(c/512) by omega,show 3*c-1=554+2^9*(3*(c/512)) by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,show shortcutStep^[9] 184=10 by decide,
      show shortcutStep^[9] 554=10 by decide,show shortcutSlope 9 184=27 by decide,
      show shortcutSlope 9 554=9 by decide]
    omega
  · refine ⟨9,9,?_⟩
    rw [show c-1=236+2^9*(c/512) by omega,show 3*c-1=710+2^9*(3*(c/512)) by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,show shortcutStep^[9] 236=38 by decide,
      show shortcutStep^[9] 710=38 by decide,show shortcutSlope 9 236=81 by decide,
      show shortcutSlope 9 710=27 by decide]
    omega

def Edge (m h : ℕ) : Prop := ReachesOne (crest m h) ↔ ReachesOne (crest m (h+1))
def Below (v : ℕ) := ∀ m h, Odd m → 1 < 2^h*m → price m h < v → Edge m h

private theorem reach_of_meet {x y : ℕ} (e : Meet x y) : ReachesOne x ↔ ReachesOne y := by
  obtain ⟨i,j,e⟩ := e
  have a := label_iterate reachesOne_shortcut_invariant i x
  rw [e] at a
  exact a.trans (label_iterate reachesOne_shortcut_invariant j y).symm

/-- The initial interval is available at the actual caller price. -/
theorem interval {v : ℕ} (low : Below v) (n : ℕ) (p : 0 < n)
    (cash : 2^133*((n+1)/2)<v) : ReachesOne n := by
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
    have cmp : Edge m a := low m a om (by omega) ((budget m a).2.trans_lt (by rw [←e]; exact cash))
    have f (d : ℕ) : ReachesOne (2^d*m-1) ↔ ReachesOne (crest m d) := by
      have link := label_iterate reachesOne_shortcut_invariant d (2^d*m-1)
      rw [ForwardFreeHalving.iterate_pow_two _ _ mp] at link
      exact link
    have eq : n=2^(a+1)*m-1 := by rw [pow_succ,show 2^a*2*m=2*(2^a*m) by ring]; omega
    rw [eq]
    exact (f _).mpr (cmp.mp ((f a).mp (ih _ (by omega) (by omega) (by omega))))

def Funded (v x : ℕ) := ∃ y, 0 < y ∧ 2^133*((y+1)/2) < v ∧ Meet x y

theorem pay {v x : ℕ} (low : Below v) (f : Funded v x) : ReachesOne x := by
  obtain ⟨y,p,b,e⟩ := f
  exact (reach_of_meet e).mpr (interval low _ p b)

def Remaining : Prop :=
  ∀ m h, Odd m → 1 < 2^h*m → ¬ Stop (3^h*m) →
    ¬ Meet (crest m h) (crest m (h+1)) →
    ¬ Meet (crest m h) (crest m (h+3)) →
    ¬ (Funded (price m h) (crest m h) ∧
       (Funded (price m h) (crest m (h+1)) ∨ Funded (price m h) (crest m (h+3)))) →
    Below (price m h) → Edge m h

theorem close (rest : Remaining) (m h : ℕ) (om : Odd m) (p : 1 < 2^h*m)
    (low : Below (price m h)) : Edge m h := by
  let c := 3^h*m
  have oc : Odd c := ((by decide : Odd (3:ℕ)).pow).mul om
  have e : crest m (h+1)=3*c-1 := by unfold crest; dsimp [c]; rw [pow_succ]; ring_nf
  by_cases hit : Stop c
  · apply reach_of_meet
    rw [e]
    exact stopped oc hit
  by_cases one : Meet (crest m h) (crest m (h+1))
  · exact reach_of_meet one
  have via (link : ReachesOne (crest m h) ↔ ReachesOne (crest m (h+3))) : Edge m h := by
    have mp : 0 < m := by obtain ⟨v,hv⟩ := om; omega
    have high := low m (h+2) om (by
      rw [show 2^(h+2)*m=4*(2^h*m) by rw [pow_add]; ring]; omega) (cheaper mp hit)
    have middle : Edge m (h+1) := by
      apply reach_of_meet
      rw [e,show crest m (h+1+1)=3*(3*c)-1 by unfold crest; dsimp [c]; rw [pow_succ,pow_succ]; ring_nf]
      have a : c%4=1 := by unfold Stop at hit; omega
      exact ⟨2,2,ForwardFreeHalving.two_meet _ (by omega)⟩
    exact link.trans (high.symm.trans middle.symm)
  by_cases three : Meet (crest m h) (crest m (h+3))
  · exact via (reach_of_meet three)
  by_contra no
  apply no
  apply rest m h om p hit one three _ low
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
  exact interval (below (2^133*((n+1)/2)+1)) n pn (by omega)

#print axioms cheaper
#print axioms interval
#print axioms close
#print axioms reduction
end CollatzConjecture.TriplingForwardPrice
