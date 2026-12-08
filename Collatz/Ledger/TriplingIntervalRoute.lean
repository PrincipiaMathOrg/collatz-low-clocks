import Collatz.Ledger.TriplingRevisedRank

/-! Exact affine route checks and interval-cover trees. -/

namespace CollatzConjecture.TriplingAffineRoute

abbrev Form := ℕ × ℕ

def value (x : Form) (k : ℕ) := x.1+x.2*k

private def fits (A S C fee : ℕ) (x : Form) : Bool :=
  decide (fee*x.1 ≤ C*A ∧ fee*x.2 ≤ C*S)

private def move (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

private def walk (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (move afford x op).bind (fun y => walk afford y rest)

private def checked (afford : Form → Bool) (a s : ℕ) (word : List ℕ) : Bool :=
  match walk afford (a,s) word with
  | none => false
  | some y => decide (0 < y.1 ∧ y.1 < a ∧ y.2 ≤ s)

def checkRoute (a s C : ℕ) (word : List ℕ) : Bool :=
  checked (fits a s C 1) a s word

private theorem linear (k b t a s J L e f : ℕ) (h : J*b+e=L*a+f) (h' : J*t=L*s) :
    J*(b+t*k)+e=L*(a+s*k)+f := by
  nlinarith only [h,congrArg (fun v:ℕ => v*k) h']

private theorem test_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) :
    (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := by rw [Nat.even_iff];omega
  simpa [shortcutStep,e] using hp (2*n)

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x%2=1) (eqn : 2*y=3*x+1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x=y := by rw [shortcutStep,ite_eq_right odd];omega
  simpa [step] using hp x

private theorem move_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (x : Form) (op : ℕ) (y : Form) (hm : move afford x op=some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [move] at hm; subst y
    simpa [value,Nat.mul_add,Nat.mul_assoc] using (double_label hp (a+s*k)).symm
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a/2) (s/2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero,Nat.one_mul] at eqn
      change P (a+s*k) ↔ P (a/2+s/2*k)
      nth_rw 1 [←eqn];exact double_label hp _
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3*a+1)/2) (3*s/2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2*a-1)/3) (2*s/3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9*a-1) (9*s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a+s*k := by omega
      have g := gate (a,s) pos mod h.2.2
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9*(a+s*k)-1=(9*a-1)+9*s*k by omega]
    · contradiction
  · simp only [move] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a+1)/9) (s/9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a+1)/9) (s/9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a+1)/9+s/9*k := by omega
      have g := gate ((a+1)/9,s/9) pos mod h.2.2
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9*((a+1)/9+s/9*k)-1=a+s*k by omega]
    · contradiction
  · simp [move] at hm

private theorem walk_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (word : List ℕ) (x y : Form) (hw : walk afford x word=some y) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil => simpa [walk] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [walk] at hw
    cases e : move afford x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      exact (move_label hp gate x op z e).trans (ih z hw)

private theorem checked_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s k : ℕ} {word : List ℕ} {afford : Form → Bool}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1))) (h : checked afford a s word=true) :
    ∃ m, 0 < m ∧ m < a+s*k ∧ (P (a+s*k) ↔ P m) := by
  unfold checked at h
  cases e : walk afford (a,s) word with
  | none => simp [e] at h
  | some y =>
    simp only [e,decide_eq_true_eq] at h
    refine ⟨value y k,?_,?_,walk_label hp gate word (a,s) y e⟩
    · dsimp [value];omega
    · have := Nat.mul_le_mul_right k h.2.2;dsimp [value];omega

private theorem fits_sound {A S C fee : ℕ} {x : Form} (k : ℕ) (hf : fits A S C fee x=true) :
    fee*value x k ≤ C*(A+S*k) := by
  simp only [fits,decide_eq_true_eq] at hf
  dsimp [value]
  nlinarith only [hf.1,Nat.mul_le_mul_right k hf.2]

theorem route_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s C : ℕ} {word : List ℕ} (h : checkRoute a s C word=true) (k : ℕ)
    (gate : ∀ c, 0 < c → c%9=1 → c ≤ C*(a+s*k) → (P c ↔ P (9*c-1))) :
    ∃ m, 0 < m ∧ m < a+s*k ∧ (P (a+s*k) ↔ P m) := by
  apply checked_sound hp _ h
  intro c hc hm fits'
  exact gate _ hc hm (by simpa using fits_sound k fits')

private def avoids (x : Form) (m r : ℕ) : Bool :=
  let g := x.2.gcd m
  decide (x.1%g≠r%g)

private theorem avoids_sound {x : Form} {m r : ℕ} (h : avoids x m r=true) (k : ℕ) :
    value x k % m ≠ r := by
  simp only [avoids,decide_eq_true_eq] at h
  intro eqn
  let g := x.2.gcd m
  have hmod := congrArg (fun n => n%g) eqn
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right x.2 m)] at hmod
  have zero : x.2%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x.2 m)
  have same := test_mod x.1 x.2 k g (x.1%g) rfl zero
  exact h (same.symm.trans hmod)

def light (x : Form) : Bool :=
  avoids x 4 1 && avoids x 8192 2031 && avoids x 262144 194543 &&
  avoids x 4782969 1 && avoids x 4782969 4782952 &&
  avoids x 1099511627776 1099511627759 && avoids x 1099511627776 1099511627768 &&
  avoids x 1099511627776 1099511627775 && avoids x 1099511627776 0

theorem light_sound {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {c : Form} (h : light c=true) (k : ℕ) : W (value c k) ≤ value c k := by
  simp only [light,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h4,h8⟩,h262⟩,h31⟩,h317⟩,h217⟩,h28⟩,h21⟩,h20⟩ := h
  have mod4 := avoids_sound h4 k
  have mod16 : value c k%16≠1 := by omega
  apply hw.2.2 _ _ (Or.inl mod4) (avoids_sound h262 k)
  simp [extendedTriplingWeight,mod16,avoids_sound h8 k,avoids_sound h31 k,
    avoids_sound h317 k,avoids_sound h217 k,avoids_sound h28 k,
    avoids_sound h21 k,avoids_sound h20 k]

def checkIntervalRoute (a s F den : ℕ) (w : List ℕ) : Bool :=
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  match walk (fun x => light x && small 1 x) (a,s) w with
  | none => false
  | some x => decide (0<x.1) && small den x

theorem interval_route_sound_of_budget {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {B a s F den : ℕ} {w : List ℕ}
    (pass : checkIntervalRoute a s F den w=true) (k : ℕ)
    (budget : F*(a+s*k) ≤ W B) (below : TriplingAgreementBelowWith W P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  let small (fee : ℕ) (x : Form) := decide (fee*x.1 < F*a ∧ fee*x.2 ≤ F*s)
  have bound {fee : ℕ} {x : Form} (h : small fee x=true) : fee*value x k < F*(a+s*k) := by
    obtain ⟨base,slope⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]
  let pay (x : Form) := light x && small 1 x
  change (match walk pay (a,s) w with | none => false | some x => decide (0<x.1) && small den x)=true at pass
  cases path : walk pay (a,s) w with
  | none => simp [path] at pass
  | some x =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨value x k,by dsimp [value]; have := pass.1; omega,bound pass.2,?_⟩
    apply walk_label hp _ w (a,s) x path
    intro c hc hm paid
    obtain ⟨light',size⟩ := Bool.and_eq_true_iff.mp paid
    have strict : value c k < F*(a+s*k) := by simpa using bound size
    exact below _ hc hm ((light_sound hw light' k).trans_lt (strict.trans_le budget))

theorem interval_route_sound {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {a s F den : ℕ} {w : List ℕ}
    (pass : checkIntervalRoute a s F den w=true) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (F*(a+s*k))) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) :=
  interval_route_sound_of_budget hp hw pass k
    ((extendedTriplingWeight_ge _).trans (hw.1 _)) below

private def fee (c : Form) : ℕ := if light c then 1 else 1048576

def checkPricedRoute (a s C : ℕ) (word : List ℕ) : Bool :=
  checked (fun c => fits a s C (fee c) c) a s word

theorem priced_route_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {a s C : ℕ} {word : List ℕ} (h : checkPricedRoute a s C word=true) (k : ℕ)
    (gate : ∀ c, 0 < c → c%9=1 → W c ≤ C*(a+s*k) → (P c ↔ P (9*c-1))) :
    ∃ m, 0 < m ∧ m < a+s*k ∧ (P (a+s*k) ↔ P m) := by
  apply checked_sound hp _ h
  intro c hc hm fits'
  apply gate _ hc hm
  apply le_trans _ (fits_sound k fits')
  by_cases hlight : light c=true
  · simpa [fee,hlight] using light_sound hw hlight k
  · simpa [fee,hlight] using hw.2.1 (value c k)

theorem initial_segment_of_integer_descent {P : ℕ→Prop} {N : ℕ}
    (desc : ∀ n, 2 ≤ n → n ≤ N → ∃ m, 0 < m ∧ m < n ∧ (P n ↔ P m))
    (n : ℕ) (hp : 0 < n) (hn : n ≤ N) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=1
    · rw [h]
    · obtain ⟨m,hm,hmn,labels⟩ := desc n (by omega) hn
      exact labels.trans (ih m hmn hm (by omega))

def Covers (check : ℕ → ℕ → ℕ → List ℕ → Bool) (C : ℕ) :=
  ∀ n, 2 ≤ n → ∃ a s k word, n=a+s*k ∧ check a s C word=true

theorem blanket_of_routes {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {B C : ℕ}
    (below : TriplingAgreementBelowWith W P B) (cover : Covers checkRoute C)
    (n : ℕ) (hn : 0 < n) (hb : 1048576*C*n < W B) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) _ _ hn (le_refl n)
  intro z hz hzn
  obtain ⟨a,s,k,w,rfl,pass⟩ := cover z hz
  apply route_sound hp pass k
  intro c hc hm cap
  apply below _ hc hm
  apply lt_of_le_of_lt (hw.2.1 c)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 1048576 cap)
  simpa [Nat.mul_assoc] using lt_of_le_of_lt (Nat.mul_le_mul_left (1048576*C) hzn) hb

theorem blanket_of_priced_routes {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {B C : ℕ}
    (below : TriplingAgreementBelowWith W P B) (cover : Covers checkPricedRoute C)
    (n : ℕ) (hn : 0 < n) (hb : C*n < W B) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) _ _ hn (le_refl n)
  intro z hz hzn
  obtain ⟨a,s,k,w,rfl,pass⟩ := cover z hz
  apply priced_route_sound hp hw pass k
  intro c hc hm cap
  exact below _ hc hm (lt_of_le_of_lt (cap.trans (Nat.mul_le_mul_left C hzn)) hb)

def checkLightRoute (a s C : ℕ) (word : List ℕ) : Bool :=
  checked (fun c => light c && fits a s C 1 c) a s word

private theorem walk_mono {u v : Form → Bool} (h : ∀ c, u c=true → v c=true)
    (w : List ℕ) (x y : Form) (eqn : walk u x w=some y) : walk v x w=some y := by
  induction w generalizing x with
  | nil => exact eqn
  | cons op w ih =>
    simp only [walk] at eqn ⊢
    cases e : move u x op with
    | none => simp [e] at eqn
    | some z =>
      have moved : move v x op=some z := by
        rcases op with _|_|_|_|_|_|op
        · exact e
        · exact e
        · exact e
        · exact e
        · simp only [move] at e ⊢
          split at e
          · rename_i g
            rw [ite_eq_left ⟨g.1,g.2.1,h _ g.2.2⟩];exact e
          · contradiction
        · simp only [move] at e ⊢
          split at e
          · rename_i g
            rw [ite_eq_left ⟨g.1,g.2.1,h _ g.2.2⟩];exact e
          · contradiction
        · exact e
      rw [e] at eqn
      rw [moved]
      exact ih z eqn

theorem checkLightRoute_priced {a s C : ℕ} {w : List ℕ} (hc : checkLightRoute a s C w=true) :
    checkPricedRoute a s C w=true := by
  unfold checkLightRoute checked at hc
  unfold checkPricedRoute checked
  split at hc
  · contradiction
  · rename_i y eqn
    rw [walk_mono (v:=fun c => fits a s C (fee c) c) (fun c h => by
      have pair : light c=true ∧ fits a s C 1 c=true := by simpa only [Bool.and_eq_true] using h
      obtain ⟨light',cap⟩ := pair
      simpa [fee,light'] using cap) w _ y eqn]
    exact hc

theorem covers_priced_of_light {C : ℕ} (hc : Covers checkLightRoute C) :
    Covers checkPricedRoute C := by
  intro n hn
  obtain ⟨a,s,k,w,e,h⟩ := hc n hn
  exact ⟨a,s,k,w,e,checkLightRoute_priced h⟩

end CollatzConjecture.TriplingAffineRoute

namespace CollatzConjecture.TriplingDescentWords

inductive Tree where
  | leaf (word : List ℕ)
  | two (a b : Tree)
  | three (a b c : Tree)

def accepts (check : ℕ → ℕ → ℕ → List ℕ → Bool) (C : ℕ) :
    Tree → ℕ → ℕ → Bool
  | .leaf w, a, s => check a s C w
  | .two l r, a, s => accepts check C l a (2*s) && accepts check C r (a+s) (2*s)
  | .three l m r, a, s => accepts check C l a (3*s) &&
      accepts check C m (a+s) (3*s) && accepts check C r (a+2*s) (3*s)

theorem covers_tree {check : ℕ → ℕ → ℕ → List ℕ → Bool} {C : ℕ}
    (tree : Tree) (a s k : ℕ) (h : accepts check C tree a s=true) :
    ∃ u v j w, a+s*k=u+v*j ∧ check u v C w=true := by
  induction tree generalizing a s k with
  | leaf w => exact ⟨a,s,k,w,rfl,h⟩
  | two l r hl hr =>
    simp only [accepts,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · rw [e,show a+s*(2*j)=a+(2*s)*j by ring]
      exact hl _ _ _ h.1
    · rw [e,show a+s*(2*j+1)=a+s+(2*s)*j by ring]
      exact hr _ _ _ h.2
  | three l m r hl hm hr =>
    simp only [accepts,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · rw [e,show a+s*(3*j)=a+(3*s)*j by ring]
      exact hl _ _ _ h.1.1
    · rw [e,show a+s*(3*j+1)=a+s+(3*s)*j by ring]
      exact hm _ _ _ h.1.2
    · rw [e,show a+s*(3*j+2)=a+2*s+(3*s)*j by ring]
      exact hr _ _ _ h.2

end CollatzConjecture.TriplingDescentWords

