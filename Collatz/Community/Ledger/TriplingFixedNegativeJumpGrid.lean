import Collatz.Community.Ledger.TriplingBareNegativeOne48

/-! # Fixed-grade negative tower jumps and their normalized floor

At any positive grade the jumps on the hard half of the odd cofactors
determine all higher negative grades at the same positive ternary unit.
The calibration uses ordinary iterates of x ↦ 4x+1 and a ternary lift.
The hard-half comparison is the hypothesis throughout.

The coordinating root supplied the calibration, 313 independently checked
the orbit, and the paired review checked both cofactor domains. The arithmetic
lift and ordinary normalization come from the accepted BareNegativeOne48.
-/

namespace CollatzConjecture.TriplingFixedNegativeJumpGrid

open TriplingBareNegativeOne48
open private B same_trit minus_run halves from Collatz.Community.Ledger.TriplingBareNegativeOne48

private abbrev Inv (P : ℕ → Prop) := ∀ n : ℕ, P n ↔ P (shortcutStep n)
private abbrev N (P : ℕ → Prop) (g u : ℕ) := P (3^g*u-1)
private abbrev Jump (P : ℕ → Prop) (G : ℕ) :=
  ∀ w : ℕ, 0<w → Odd w → (3^G*w)%4=1 → (N P G w ↔ N P (G+1) w)

private theorem strip_power (p n : ℕ) (hp : 1<p) (hn : 0<n) :
    ∃ d q : ℕ, 0<q ∧ ¬p ∣ q ∧ n=p^d*q := by
  let d := padicValNat p n
  let q := n.divMaxPow p
  have shape : q*p^d=n := Nat.divMaxPow_mul_pow_padicValNat p n
  have pos : 0<q := by
    by_contra! bad
    rw [show q=0 by omega,Nat.zero_mul] at shape
    omega
  exact ⟨d,q,pos,Nat.not_dvd_divMaxPow hp (Nat.ne_of_gt hn),shape.symm.trans (Nat.mul_comm _ _)⟩

private theorem odd_step {P} (hp : Inv P) (t : ℕ) : P (2*t+1) ↔ P (3*t+2) := by
  have step : shortcutStep (2*t+1)=3*t+2 := by
    unfold shortcutStep
    rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  simpa only [step] using hp (2*t+1)

private theorem easy_half {P} (hp : Inv P) (c : ℕ) (hc : c%4=3) :
    P (c-1) ↔ P (3*c-1) := by
  let t := c/4
  have form : c=4*t+3 := by dsimp [t]; omega
  rw [form,show 4*t+3-1=2*(2*t+1) by omega,show 3*(4*t+3)-1=4*(3*t+2) by omega]
  exact (halves hp 1 (2*t+1)).trans ((odd_step hp t).trans (halves hp 2 (3*t+2)).symm)

private theorem odd_adjacent {P} (hp : Inv P) {G : ℕ} (jump : Jump P G)
    (s q : ℕ) (hq : 0<q) (oq : Odd q) : N P (G+s) q ↔ N P (G+s+1) q := by
  let w := 3^s*q
  let c := 3^G*w
  have wp : 0<w := Nat.mul_pos (pow_pos (by decide) _) hq
  have ow : Odd w := ((by decide : Odd (3:ℕ)).pow).mul oq
  have oc : Odd c := ((by decide : Odd (3:ℕ)).pow).mul ow
  have base : P (c-1) ↔ P (3*c-1) := by
    by_cases hard : c%4=1
    · have h := jump w wp ow hard
      change P (c-1) ↔ P (3^(G+1)*w-1) at h
      rwa [show 3^(G+1)*w=3*c by dsimp [c]; rw [pow_succ]; ring] at h
    · exact easy_half hp c (by have := Nat.odd_iff.mp oc; omega)
  have same : c=3^(G+s)*q := by dsimp [c,w]; rw [pow_add]; ring
  have next : 3*c=3^(G+s+1)*q := by rw [same,pow_succ]; ring
  rwa [next,same] at base

private theorem normalize_two {P} (hp : Inv P) (g d q : ℕ) (hq : 0<q) :
    N P g (2^d*q) ↔ N P (g+d) q := by
  unfold N
  rw [show 3^g*(2^d*q)=2^d*(3^g*q) by ring,
      show 3^(g+d)*q=3^d*(3^g*q) by rw [pow_add]; ring]
  exact minus_run hp d (3^g*q) (by positivity)

private theorem adjacent {P} (hp : Inv P) {G : ℕ} (jump : Jump P G)
    (s u : ℕ) (hu : 0<u) : N P (G+s) u ↔ N P (G+s+1) u := by
  obtain ⟨d,q,hq,unit,rfl⟩ := strip_power 2 u (by decide) hu
  have lo := normalize_two hp (G+s) d q hq
  have hi := normalize_two hp (G+s+1) d q hq
  rw [show G+s+d=G+(s+d) by omega] at lo
  rw [show G+s+1+d=G+(s+d)+1 by omega] at hi
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  exact lo.trans ((odd_adjacent hp jump (s+d) q hq oq).trans hi.symm)

private theorem plateau {P} (hp : Inv P) {G : ℕ} (jump : Jump P G)
    (s u : ℕ) (hu : 0<u) : N P G u ↔ N P (G+s) u := by
  induction s with
  | zero => rfl
  | succ s ih => exact ih.trans (adjacent hp jump s u hu)

private theorem odd_predecessor {P} (hp : Inv P) (u : ℕ) (unit : ¬3 ∣ u) :
    ∃ a y : ℕ, 0<y ∧ Odd y ∧ 3*y+1=2^a*u ∧ (P y ↔ P u) := by
  let q := u/3
  have nz : u%3≠0 := fun h => unit (Nat.dvd_of_mod_eq_zero h)
  rcases (show u%3=1 ∨ u%3=2 by omega) with one | two
  · have h := odd_step hp (2*q)
    rw [show 2*(2*q)+1=4*q+1 by omega,show 3*(2*q)+2=2*u by dsimp [q]; omega] at h
    refine ⟨2,4*q+1,by omega,⟨2*q,by omega⟩,?_,h.trans (halves hp 1 u)⟩
    dsimp [q]
    omega
  · have h := odd_step hp q
    rw [show 3*q+2=u by dsimp [q]; omega] at h
    refine ⟨1,2*q+1,by omega,⟨q,rfl⟩,?_,h⟩
    dsimp [q]
    omega

private theorem crest_label {P} (hp : Inv P) (x : ℕ) (hx : Odd x) : P (4*x+1) ↔ P x := by
  obtain ⟨t,rfl⟩ := hx
  have h := odd_step hp (4*t+2)
  rw [show 2*(4*t+2)+1=4*(2*t+1)+1 by omega,show 3*(4*t+2)+2=4*(3*t+2) by omega] at h
  exact h.trans ((halves hp 2 (3*t+2)).trans (odd_step hp t).symm)

/-- Iterating the ordinary predecessor x ↦ 4x+1 multiplies 3x+1 by four. -/
private def crestIter : ℕ → ℕ → ℕ
  | 0, y => y
  | r+1, y => 4*crestIter r y+1

private theorem crest_orbit {P} (hp : Inv P) (r y : ℕ) (hy : 0<y) (oy : Odd y) :
    0<crestIter r y ∧ Odd (crestIter r y) ∧ (P (crestIter r y) ↔ P y) ∧
      3*crestIter r y+1=4^r*(3*y+1) := by
  induction r with
  | zero => exact ⟨hy,oy,Iff.rfl,by simp [crestIter]⟩
  | succ r ih =>
    obtain ⟨_,ox,label,id⟩ := ih
    simp only [crestIter]
    refine ⟨by omega,⟨2*crestIter r y,by omega⟩,(crest_label hp _ ox).trans label,?_⟩
    calc
      3*(4*crestIter r y+1)+1=4*(3*crestIter r y+1) := by ring
      _=4^(r+1)*(3*y+1) := by rw [id,pow_succ]; ring

private theorem hard_arms {P} (hp : Inv P) (x : ℕ) :
    P (3*(4*x+1)-1) ↔ P (9*x+2) := by
  rw [show 3*(4*x+1)-1=2*(2*(3*x)+1) by omega]
  have odd := odd_step hp (3*x)
  rw [show 3*(3*x)+2=9*x+2 by ring] at odd
  exact (halves hp 1 (2*(3*x)+1)).trans odd

/-- An actual hard-half jump whose lower arm has the label of the supplied ternary unit. -/
private theorem calibration {P} (hp : Inv P) {G : ℕ} (jump : Jump P G)
    (u : ℕ) (hu : 0<u) (unit : ¬3 ∣ u) : ∃ s : ℕ, P u ↔ N P (G+s) u := by
  obtain ⟨a,y,yp,yo,scale,yu⟩ := odd_predecessor hp u unit
  let z := 2^a*u
  let f := 4^(G+1)*z
  have z1 : z%3=1 := by change (2^a*u)%3=1; rw [← scale]; omega
  have f1 : f%3=1 := by
    dsimp only [f]
    rw [Nat.mul_mod,Nat.pow_mod,show 4%3=1 by decide,one_pow,z1]
    decide
  obtain ⟨i,b,lift⟩ := same_trit G f 1 (by omega) (by rw [f1])
  let r := 31*i+G
  let x := crestIter r y
  have exp : B^i=4^(31*i) := by
    rw [pow_mul,show B=4^31 by decide]
  have raised : 4^(r+1)*(3*y+1)=1+3^(G+1)*b := by
    calc
      4^(r+1)*(3*y+1)=B^i*f := by
        rw [exp,scale]
        dsimp only [r,f,z]
        rw [show 31*i+G+1=31*i+(G+1) by omega,pow_add]
        ring
      _=1+3^(G+1)*b := by rw [lift,Nat.add_comm 1 G]
  obtain ⟨_,_,xy,orbit⟩ := crest_orbit hp r y yp yo
  change P x ↔ P y at xy
  change 3*x+1=4^r*(3*y+1) at orbit
  have eqn : 3*(4*x+1)+1=1+3*(3^G*b) := by
    calc
      3*(4*x+1)+1=4*(3*x+1) := by ring
      _=4^(r+1)*(3*y+1) := by rw [orbit,pow_succ]; ring
      _=1+3*(3^G*b) := by rw [raised,pow_succ]; ring
  have crest : 4*x+1=3^G*b := by omega
  have bp : 0<b := by
    by_contra! zero
    rw [show b=0 by omega,Nat.mul_zero] at crest
    omega
  have bo : Odd b := by
    apply Nat.odd_iff.mpr
    by_contra odd
    have even : 2 ∣ b := by omega
    obtain ⟨t,ht⟩ := even
    rw [ht,show 3^G*(2*t)=2*(3^G*t) by ring] at crest
    omega
  have hard := jump b bp bo (by rw [← crest]; omega)
  change P (3^G*b-1) ↔ P (3^(G+1)*b-1) at hard
  have upper : 3^(G+1)*b=3*(4*x+1) := by rw [crest,pow_succ]; ring
  rw [upper,← crest,show 4*x+1-1=4*x by omega] at hard
  have link : P x ↔ P (9*x+2) := (halves hp 2 x).symm.trans (hard.trans (hard_arms hp x))
  have binary : (2:ℕ)^(2*r)=4^r := by rw [pow_mul,show (2:ℕ)^2=4 by decide]
  have terminal : 9*x+2+1=2^(2*r+a)*(3*u) := by
    calc
      9*x+2+1=3*(3*x+1) := by ring
      _=2^(2*r+a)*(3*u) := by rw [orbit,scale,pow_add (2:ℕ) (2*r) a,binary]; ring
  have run := minus_run hp (2*r+a) (3*u) (Nat.mul_pos (by decide) hu)
  rw [show 2^(2*r+a)*(3*u)-1=9*x+2 by omega,
      show 3^(2*r+a)*(3*u)=3^(2*r+a+1)*u by rw [pow_succ]; ring] at run
  have beyond : G≤2*r+a+1 := by dsimp [r]; omega
  refine ⟨2*r+a+1-G,?_⟩
  change P u ↔ P (3^(G+(2*r+a+1-G))*u-1)
  rw [show G+(2*r+a+1-G)=2*r+a+1 by omega]
  exact (xy.trans yu).symm.trans (link.trans run)

/-- At a fixed positive grade, the hard-half jumps are exactly the normalized upper floor. -/
theorem deep_jump_iff_negative_floor {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (G : ℕ) (hG : 1 ≤ G) :
    (∀ w : ℕ, 0 < w → Odd w → (3 ^ G * w) % 4 = 1 →
      (P (3 ^ G * w - 1) ↔ P (3 ^ (G + 1) * w - 1))) ↔
    (∀ s u : ℕ, 0 < u → ¬ 3 ∣ u →
      (P (3 ^ (G + s) * u - 1) ↔ P u)) := by
  have inv : Inv P := by
    intro n
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hG)
  constructor
  · intro jump s u hu unit
    obtain ⟨t,anchor⟩ := calibration inv (G:=g+1) jump u hu unit
    exact (plateau inv jump s u hu).symm.trans ((plateau inv jump t u hu).trans anchor.symm)
  · intro floor w hw _ _
    obtain ⟨v,u,hu,unit,shape⟩ := strip_power 3 w (by decide) hw
    have lo := floor v u hu unit
    have hi := floor (v+1) u hu unit
    rw [shape,show 3^(g+1)*(3^v*u)=3^(g+1+v)*u by rw [pow_add]; ring,
        show 3^(g+1+1)*(3^v*u)=3^(g+1+(v+1))*u by simp only [pow_add]; ring]
    exact lo.trans hi.symm

#print axioms deep_jump_iff_negative_floor

end CollatzConjecture.TriplingFixedNegativeJumpGrid
